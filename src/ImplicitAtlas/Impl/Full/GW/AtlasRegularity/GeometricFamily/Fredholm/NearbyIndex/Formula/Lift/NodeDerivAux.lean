import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeOpSmooth

/-!
# Auxiliary Exponential Variation Lemmas Near an Unsmoothed Node

Defines the 1-parameter exponential variation `nodeExpH` and its chart coordinate `nodeExpUf`
near an unsmoothed node, proves `C^2` regularity and `s = 0` derivatives, and establishes the
mixed-partial identity `nodeExpUf_slice_hasDerivAt`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- Mixed partial derivative identity for `C^2` maps `ℝ × PlaneCoord → E`. -/
lemma hasDerivAt_slice_plane {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {U : ℝ × PlaneCoord → E} {y : PlaneCoord}
    (hU : ContDiffAt ℝ 2 U (0, y)) (v : PlaneCoord) :
    HasDerivAt (fun s => fderiv ℝ (fun y' => U (s, y')) y v)
      (fderiv ℝ (fun y' => deriv (fun s => U (s, y')) 0) y v) 0 := by
  have hev : ∀ᶠ q in 𝓝 ((0 : ℝ), y), ContDiffAt ℝ 2 U q := hU.eventually (by simp)
  have hf : ∀ᶠ q in 𝓝 ((0 : ℝ), y), HasFDerivAt U (fderiv ℝ U q) q :=
    hev.mono fun q hq => (hq.differentiableAt (by norm_num)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) (0, y)) (0, y) :=
    ((hU.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have hsym := second_derivative_symmetric_of_eventually hf h2 (1, 0) (0, v)
  have cs : Tendsto (fun s : ℝ => (s, y)) (𝓝 0) (𝓝 (0, y)) :=
    tendsto_id.prod_mk_nhds tendsto_const_nhds
  have cy : Tendsto (fun y' : PlaneCoord => ((0 : ℝ), y')) (𝓝 y) (𝓝 (0, y)) :=
    tendsto_const_nhds.prod_mk_nhds tendsto_id
  have hl : HasDerivAt (fun s : ℝ => fderiv ℝ U (s, y) (0, v))
      (fderiv ℝ (fderiv ℝ U) (0, y) (1, 0) (0, v)) 0 := by
    have hp : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : PlaneCoord)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y)
    simpa using (h2.comp_hasDerivAt (0 : ℝ) hp).clm_apply
      (hasDerivAt_const (0 : ℝ) ((0 : ℝ), v))
  have eqs : ∀ᶠ s in 𝓝 (0 : ℝ),
      fderiv ℝ (fun y' => U (s, y')) y v = fderiv ℝ U (s, y) (0, v) := by
    refine (cs.eventually hf).mono fun s hs => ?_
    have hp : HasFDerivAt (fun y' : PlaneCoord => (s, y'))
        (ContinuousLinearMap.inr ℝ ℝ PlaneCoord) y :=
      (hasFDerivAt_const s y).prod (hasFDerivAt_id y)
    exact congrArg (fun L : PlaneCoord →L[ℝ] E => L v) (hs.comp y hp).fderiv
  have eqy : (fun y' => deriv (fun s => U (s, y')) 0) =ᶠ[𝓝 y]
      fun y' => fderiv ℝ U (0, y') (1, 0) := by
    refine (cy.eventually hf).mono fun y' hy' => ?_
    have hp : HasDerivAt (fun s : ℝ => (s, y')) ((1 : ℝ), (0 : PlaneCoord)) 0 :=
      (hasDerivAt_id (0 : ℝ)).prod (hasDerivAt_const (0 : ℝ) y')
    exact (hy'.comp_hasDerivAt (0 : ℝ) hp).deriv
  have hr : HasFDerivAt (fun y' => fderiv ℝ U (0, y') (1, 0))
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : PlaneCoord))).comp
        ((fderiv ℝ (fderiv ℝ U) (0, y)).comp (ContinuousLinearMap.inr ℝ ℝ PlaneCoord))) y := by
    have hp : HasFDerivAt (fun y' : PlaneCoord => ((0 : ℝ), y'))
        (ContinuousLinearMap.inr ℝ ℝ PlaneCoord) y :=
      (hasFDerivAt_const (0 : ℝ) y).prod (hasFDerivAt_id y)
    exact (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : PlaneCoord))).hasFDerivAt.comp y
      (h2.comp y hp)
  rw [eqy.fderiv_eq, hr.fderiv]
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.apply_apply,
    ContinuousLinearMap.inr_apply, hsym.symm]
  exact hl.congr_of_eventuallyEq eqs

section NodeExp

variable {g : G I} {w : W g} {p : g.D.P} (B : BundleData I g p) (x : (w.f p).X)
  (b : B.A) (x₀ : I.X)

/-- One-parameter exponential variation `(s, y) ↦ exp_{u_p(y)}(s · w.fld p x (y))`. -/
def nodeExpH (q : ℝ × PlaneCoord) : I.X :=
  g.tube.exp (nodeBaseX B b q.2) (q.1 • w.fld p x (point g p ((B.bundle.S.chart b).symm q.2)))

/-- Chart coordinate of `nodeExpH` in `chartAt I.V x₀`. -/
def nodeExpUf (q : ℝ × PlaneCoord) : I.V :=
  letI := I.J.ac.manifold
  chartAt I.V x₀ (nodeExpH B x b q)

lemma nodeExpH_zero (hg : g.Good) (y' : PlaneCoord) :
    nodeExpH B x b (0, y') = nodeBaseX B b y' := by
  simp only [nodeExpH, zero_smul]; exact (hg.2.2.2.1.2.2.2.2.2.1 _).2.1

lemma nodeExpH_contMDiffAt (hg : g.Good) (hsm : FrameSmooth B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y' ∈ U, nodeBaseX B b y' ∈ (chartAt I.V x₀).source)
    {y : PlaneCoord} (hy : y ∈ U)
    (hc2 : ContDiffAt ℝ 2 (coordField g w p B x b) y) :
    letI := I.J.ac.manifold
    ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) 2 (nodeExpH B x b) (0, y) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  let triv := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hT := hg.2.2.2.1
  have h2n : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hbase_sm : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (nodeBaseX B b) U :=
    B.smooth_u.comp_contMDiffOn ((chart_symm_contMDiffOn B b).mono hUt)
  have hE_sm : ContDiffOn ℝ ∞ (nodeEChart B b x₀) U := nodeEChart_contDiffOn B b x₀ hsm hU hUt hx₀
  let wh : PlaneCoord → I.V := fun y' => nodeEChart B b x₀ y' (coordField g w p B x b y')
  have hwh_c2 : ContDiffAt ℝ 2 wh y :=
    ((hE_sm.contDiffAt (hU.mem_nhds hy)).of_le h2n).clm_apply hc2
  let σ : ℝ × PlaneCoord → TangentBundle 𝓘(ℝ, I.V) I.X := fun q =>
    ⟨nodeBaseX B b q.2, q.1 • w.fld p x (point g p ((B.bundle.S.chart b).symm q.2))⟩
  have hσ : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V).tangent 2 σ (0, y) := by
    have hsrc : σ (0, y) ∈ triv.source := triv.mem_source.2 (hx₀ y hy)
    have hiff : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) 2 σ (0, y) ↔
        ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) 2 (fun q => (σ q).1) (0, y) ∧
        ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) 2 (fun q => (triv (σ q)).2) (0, y) :=
      triv.contMDiffAt_iff hsrc
    refine hiff.2 ⟨?_, ?_⟩
    · have hsnd : ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, PlaneCoord) 2
          (fun q : ℝ × PlaneCoord => q.2) (0, y) := contDiffAt_snd.contMDiffAt
      change ContMDiffAt 𝓘(ℝ, ℝ × PlaneCoord) 𝓘(ℝ, I.V) 2
        (nodeBaseX B b ∘ fun q : ℝ × PlaneCoord => q.2) (0, y)
      exact ((hbase_sm.contMDiffAt (hU.mem_nhds hy)).of_le h2n).comp (0, y) hsnd
    · have hmul2 : ContDiffAt ℝ 2 (fun q : ℝ × PlaneCoord => q.1 • wh q.2) (0, y) :=
        contDiffAt_fst.smul (hwh_c2.comp (0, y) contDiffAt_snd)
      refine hmul2.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds (hU.mem_nhds hy)] with q hq
      have hχe : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (extChartAt 𝓘(ℝ, I.V) x₀) (nodeBaseX B b q.2) :=
        mdifferentiableAt_extChartAt (I := 𝓘(ℝ, I.V)) (hx₀ q.2 hq)
      have htriv : (triv (σ q)).2 =
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b q.2) (σ q).2 := by
        have e : (⇑χ : I.X → I.V) = ⇑(extChartAt 𝓘(ℝ, I.V) x₀) := rfl
        rw [e, TangentBundle.trivializationAt_apply, hχe.mfderiv]; rfl
      rw [htriv]
      change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b q.2)
          (q.1 • w.fld p x (point g p ((B.bundle.S.chart b).symm q.2))) =
        q.1 • mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b q.2)
          (B.e b ((B.bundle.S.chart b).symm q.2)
            ((B.e b ((B.bundle.S.chart b).symm q.2)).symm
              (w.fld p x (point g p ((B.bundle.S.chart b).symm q.2)))))
      rw [map_smul, ContinuousLinearEquiv.apply_symm_apply]
  have h0src : σ (0, y) ∈ g.tube.source := by
    simp only [σ, zero_smul]; exact (hT.2.2.2.2.2.1 _).1
  exact ((hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0src)).of_le h2n).comp (0, y) hσ

lemma nodeExpUf_contDiffAt (hg : g.Good) (hsm : FrameSmooth B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y' ∈ U, nodeBaseX B b y' ∈ (chartAt I.V x₀).source)
    {y : PlaneCoord} (hy : y ∈ U)
    (hc2 : ContDiffAt ℝ 2 (coordField g w p B x b) y) :
    ContDiffAt ℝ 2 (nodeExpUf B x b x₀) (0, y) := by
  letI := I.J.ac.manifold
  have h2n : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hH_c2 := nodeExpH_contMDiffAt B x b x₀ hg hsm hU hUt hx₀ hy hc2
  have hχ2 : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) 2 (chartAt I.V x₀) (nodeExpH B x b (0, y)) := by
    rw [nodeExpH_zero B x b hg y]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).contMDiffAt
      ((chartAt I.V x₀).open_source.mem_nhds (hx₀ y hy))).of_le h2n
  exact (hχ2.comp (0, y) hH_c2).contDiffAt

lemma nodeExpUf_hasDerivAt_zero (hg : g.Good)
    {y' : PlaneCoord}
    (hx₀ : letI := I.J.ac.manifold; nodeBaseX B b y' ∈ (chartAt I.V x₀).source) :
    HasDerivAt (fun s : ℝ => nodeExpUf B x b x₀ (s, y'))
      (nodeEChart B b x₀ y' (coordField g w p B x b y')) 0 := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  have hT := hg.2.2.2.1
  set qx := nodeBaseX B b y'
  set vx := w.fld p x (point g p ((B.bundle.S.chart b).symm y'))
  have h0s : (⟨qx, 0⟩ : I.TX) ∈ g.tube.source := (hT.2.2.2.2.2.1 qx).1
  let htriv_x := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) qx
  have hray : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V).tangent ∞ (fun v : I.V => (⟨qx, v⟩ : I.TX)) 0 := by
    have hmem : qx ∈ htriv_x.baseSet := mem_chart_source I.V qx
    haveI : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, I.V) qx) := I.J.ac.finite
    let Lx : I.V →ₗ[ℝ] I.V := (htriv_x.linearEquivAt ℝ qx hmem).toLinearMap
    have hiff_ray : ContMDiffAt 𝓘(ℝ, I.V) (𝓘(ℝ, I.V).prod 𝓘(ℝ, I.V)) ∞
        (fun v : I.V => (⟨qx, v⟩ : TangentBundle 𝓘(ℝ, I.V) I.X)) 0 ↔
        ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (fun _ : I.V => qx) 0 ∧
        ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ (fun v : I.V => (htriv_x ⟨qx, v⟩).2) 0 :=
      htriv_x.contMDiffAt_iff (htriv_x.mem_source.2 hmem)
    refine hiff_ray.2 ⟨contMDiffAt_const, ?_⟩
    exact Lx.toContinuousLinearMap.contDiff.contMDiff.contMDiffAt
  have hexp_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun v : I.V => g.tube.exp qx v) (0 : I.V) :=
    ((hT.2.2.1.contMDiffAt (hT.1.mem_nhds h0s)).comp (0 : I.V) hray).mdifferentiableAt (by simp)
  have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (g.tube.exp qx 0) := by
    rw [(hT.2.2.2.2.2.1 qx).2.1]
    exact ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
      (χ.open_source.mem_nhds hx₀)
  have hcomp_exp : HasFDerivAt (fun v : I.V => χ (g.tube.exp qx v))
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx) 0 := by
    have hm := mfderiv_comp (0 : I.V) hχ_md hexp_md
    have h1 : HasMFDerivAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (χ ∘ fun v : I.V => g.tube.exp qx v) 0
        ((mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (g.tube.exp qx 0)).comp
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun v : I.V => g.tube.exp qx v) 0)) :=
      (hχ_md.comp 0 hexp_md).hasMFDerivAt.congr_mfderiv hm
    rw [hasMFDerivAt_iff_hasFDerivAt] at h1
    have hid : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (g.tube.exp qx 0)).comp
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun v : I.V => g.tube.exp qx v) 0) =
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx := by
      have h0 : g.tube.exp qx 0 = qx := (hT.2.2.2.2.2.1 qx).2.1
      have hq' : ∀ q' (hq' : q' = qx),
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ q' : I.V →L[ℝ] I.V) =
          mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx := by rintro _ rfl; rfl
      ext v
      have hdv : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun v : I.V => g.tube.exp qx v) 0 v = v :=
        (hT.2.2.2.2.2.1 qx).2.2.1 v
      simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, hdv]
      exact congrArg (fun L : I.V →L[ℝ] I.V => L v) (hq' (g.tube.exp qx 0) h0)
    rwa [hid] at h1
  have hsmul : HasDerivAt (fun s : ℝ => s • vx) vx 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const vx
  have hcomp_exp0 : HasFDerivAt (fun v : I.V => χ (g.tube.exp qx v))
      (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx) ((0 : ℝ) • vx) := by
    simpa only [zero_smul] using hcomp_exp
  have hfin := hcomp_exp0.comp_hasDerivAt 0 hsmul
  have hwh_eq : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx vx =
      nodeEChart B b x₀ y' (coordField g w p B x b y') := by
    change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx vx =
      mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ qx
        (B.e b ((B.bundle.S.chart b).symm y') ((B.e b ((B.bundle.S.chart b).symm y')).symm vx))
    rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [← hwh_eq]
  exact hfin

end NodeExp

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
