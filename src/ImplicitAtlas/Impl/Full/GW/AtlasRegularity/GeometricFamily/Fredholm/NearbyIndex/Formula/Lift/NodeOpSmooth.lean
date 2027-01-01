import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeOp

/-!
# Smoothness of `nodeEChart`, `nodeChartPT`, and `nodeOp`

Proves `C^∞` smoothness of the chart-frame map `nodeEChart`, the chart parallel-transport map
`nodeChartPT`, and the zero-order coefficient `nodeBMat`, assembling
`nodeOp_smoothEllipticOn : (nodeOp B b x₀ g).SmoothEllipticOn U`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context} {g : G I} {p : g.D.P} (B : BundleData I g p) (b : B.A) (x₀ : I.X)

/-- Smoothness of `nodeEChart B b x₀` on `U` from `FrameSmooth B`. -/
lemma nodeEChart_contDiffOn (hsm : FrameSmooth B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y ∈ U, nodeBaseX B b y ∈ (chartAt I.V x₀).source) :
    ContDiffOn ℝ ∞ (nodeEChart B b x₀) U := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  let triv := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  rw [contDiffOn_clm_apply]; intro w
  have hcomp : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V).tangent ∞
      (fun y => (⟨nodeBaseX B b y, B.e b ((B.bundle.S.chart b).symm y) w⟩ : I.TX)) U :=
    (hsm b w).comp ((chart_symm_contMDiffOn B b).mono hUt)
      (fun y hy => (B.bundle.S.chart b).map_target (hUt hy))
  let gsec : PlaneCoord → I.TX :=
    fun y => ⟨nodeBaseX B b y, B.e b ((B.bundle.S.chart b).symm y) w⟩
  have h2 : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (fun y => (triv (gsec y)).2) U := by
    intro y hy
    have hsrc : gsec y ∈ triv.source := triv.mem_source.2 (hx₀ y hy)
    exact ((triv.contMDiffAt_iff (f := gsec) hsrc).1 (hcomp.contMDiffAt (hU.mem_nhds hy))).2.contMDiffWithinAt
  refine (contMDiffOn_iff_contDiffOn.mp h2).congr fun y hy => ?_
  have hχ : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (extChartAt 𝓘(ℝ, I.V) x₀) (nodeBaseX B b y) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, I.V)) (hx₀ y hy)
  change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y) (B.e b ((B.bundle.S.chart b).symm y) w) =
    (triv (⟨nodeBaseX B b y, B.e b ((B.bundle.S.chart b).symm y) w⟩ : I.TX)).2
  have e : (⇑χ : I.X → I.V) = ⇑(extChartAt 𝓘(ℝ, I.V) x₀) := rfl
  rw [e, TangentBundle.trivializationAt_apply, hχ.mfderiv]; rfl

/-- Open domain in `I.V × I.V` where `nodeChartPT g x₀ q.1 q.2` is smooth. -/
def nodePTDom (g : G I) (x₀ : I.X) : Set (I.V × I.V) :=
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  (χ.target ×ˢ χ.target) ∩ (fun q : I.V × I.V => (χ.symm q.2, χ.symm q.1)) ⁻¹' g.tube.target

lemma nodePTDom_isOpen (hg : g.Good) : IsOpen (nodePTDom g x₀) := by
  letI := I.J.ac.manifold
  let χ := chartAt I.V x₀
  have hcs_c : ContinuousOn (fun q : I.V × I.V => (χ.symm q.2, χ.symm q.1)) (χ.target ×ˢ χ.target) :=
    (χ.continuousOn_symm.comp continuousOn_snd fun _ h => h.2).prod
      (χ.continuousOn_symm.comp continuousOn_fst fun _ h => h.1)
  exact hcs_c.isOpen_inter_preimage (χ.open_target.prod χ.open_target) hg.2.2.2.1.2.1

/-- Joint `C^∞` smoothness of `(q₁, q₂) ↦ nodeChartPT g x₀ q₁ q₂` on `nodePTDom g x₀`. -/
lemma nodeChartPT_contDiffOn (hg : g.Good) :
    ContDiffOn ℝ ∞ (fun q : I.V × I.V => nodeChartPT g x₀ q.1 q.2) (nodePTDom g x₀) := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  let triv := trivializationAt I.V (TangentSpace 𝓘(ℝ, I.V)) x₀
  have hDpt_open : IsOpen (nodePTDom g x₀) := nodePTDom_isOpen x₀ hg
  rw [contDiffOn_clm_apply]; intro v
  have hcs_sm : ContMDiffOn 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ χ.symm χ.target :=
    contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)
  let gsec2 : I.V × I.V → I.TX := fun q => ⟨χ.symm q.2, mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q.2 v⟩
  have hsec2 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞ gsec2 (nodePTDom g x₀) := by
    intro q hq
    have hsrc : gsec2 q ∈ triv.source := triv.mem_source.2 (χ.map_target hq.1.2)
    refine ((triv.contMDiffAt_iff (f := gsec2) hsrc).2
      ⟨(hcs_sm.contMDiffAt (χ.open_target.mem_nhds hq.1.2)).comp q contDiffAt_snd.contMDiffAt, ?_⟩).contMDiffWithinAt
    refine contMDiffAt_const (c := v) |>.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.continuousAt.preimage_mem_nhds (χ.open_target.mem_nhds hq.1.2))] with q' hq'
    have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q'.2) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (χ.open_source.mem_nhds (χ.map_target hq'))
    have hχs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q'.2 :=
      (hcs_sm.mdifferentiableOn (by simp)).mdifferentiableAt (χ.open_target.mem_nhds hq')
    have hev : (χ ∘ χ.symm) =ᶠ[𝓝 q'.2] id :=
      Filter.eventually_of_mem (χ.open_target.mem_nhds hq') fun z hz => χ.right_inv hz
    have hcomp : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q'.2)).comp
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q'.2) = ContinuousLinearMap.id ℝ I.V := by
      rw [← mfderiv_comp q'.2 hχ_md hχs_md, hev.mfderiv_eq, mfderiv_id]; rfl
    have htriv : (triv (gsec2 q')).2 =
        mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q'.2) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q'.2 v) := by
      have hχe : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (extChartAt 𝓘(ℝ, I.V) x₀) (χ.symm q'.2) :=
        mdifferentiableAt_extChartAt (I := 𝓘(ℝ, I.V)) (χ.map_target hq')
      have e : (⇑χ : I.X → I.V) = ⇑(extChartAt 𝓘(ℝ, I.V) x₀) := rfl
      rw [e, TangentBundle.trivializationAt_apply, hχe.mfderiv]; rfl
    rw [htriv]
    exact congrArg (fun L : I.V →L[ℝ] I.V => L v) hcomp
  have hq1_sm : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ (fun q : I.V × I.V => χ.symm q.1) (nodePTDom g x₀) :=
    hcs_sm.comp contDiff_fst.contMDiff.contMDiffOn fun _ h => h.1.1
  let gpt : I.V × I.V → I.TX := fun q =>
    ⟨χ.symm q.1, g.tube.pt (χ.symm q.2) (χ.symm q.1) (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm q.2 v)⟩
  have hpt_tx : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V).tangent ∞ gpt (nodePTDom g x₀) :=
    hg.2.2.2.1.2.2.2.2.1.comp (hsec2.prod_mk hq1_sm) fun _ h => h.2
  have h2 : ContMDiffOn 𝓘(ℝ, I.V × I.V) 𝓘(ℝ, I.V) ∞ (fun q => (triv (gpt q)).2) (nodePTDom g x₀) := by
    intro q hq
    have hsrc : gpt q ∈ triv.source := triv.mem_source.2 (χ.map_target hq.1.1)
    exact ((triv.contMDiffAt_iff (f := gpt) hsrc).1 (hpt_tx.contMDiffAt (hDpt_open.mem_nhds hq))).2.contMDiffWithinAt
  refine (contMDiffOn_iff_contDiffOn.mp h2).congr fun q hq => ?_
  have hχe : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (extChartAt 𝓘(ℝ, I.V) x₀) (χ.symm q.1) :=
    mdifferentiableAt_extChartAt (I := 𝓘(ℝ, I.V)) (χ.map_target hq.1.1)
  change mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (χ.symm q.1) _ = _
  have e : (⇑χ : I.X → I.V) = ⇑(extChartAt 𝓘(ℝ, I.V) x₀) := rfl
  rw [e, TangentBundle.trivializationAt_apply, hχe.mfderiv]; rfl

/-- Smoothness and ellipticity of `nodeOp` on an open set `U ⊆ (B.bundle.S.chart b).target`
mapping into `(chartAt I.V x₀).source`. -/
lemma nodeOp_smoothEllipticOn (hg : g.Good) (hsm : FrameSmooth B)
    {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y ∈ U, nodeBaseX B b y ∈ (chartAt I.V x₀).source) :
    (nodeOp B b x₀ g).SmoothEllipticOn U := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  have hA_sm : ∀ d i j, IsChartClassicallySmooth U (fun y => (nodeOp B b x₀ g).A y d i j) := by
    intro d i j m
    by_cases hd : d = 0
    · simp only [nodeOp, hd, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]; exact contDiffOn_const
    · simp only [nodeOp, hd, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
      exact contDiffOn_const.mul ((contDiffOn_pi.mp (contDiffOn_pi.mp (B.bundle.J.smooth m b) i) j).mono hUt)
  refine ⟨hA_sm, ?_, fun y hy ξ hξ => nodeOp_symbol_bijective B b x₀ hUt hy hξ⟩
  have huh_cd : ContDiffOn ℝ ∞ (nodeUh B b x₀) U := by
    have hbase : ContMDiffOn 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, I.V) ∞ (nodeBaseX B b) U :=
      B.smooth_u.comp_contMDiffOn ((chart_symm_contMDiffOn B b).mono hUt)
    exact contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).comp hbase hx₀
  have hE_cd : ContDiffOn ℝ ∞ (nodeEChart B b x₀) U := nodeEChart_contDiffOn B b x₀ hsm hU hUt hx₀
  have hEinv_cd : ContDiffOn ℝ ∞ (nodeEChartInv B b x₀) U := by
    let e0 : I.V ≃ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) := (Module.finBasis ℝ I.V).equivFun
    let M : PlaneCoord → Matrix (Fin (Module.finrank ℝ I.V)) (Fin (Module.finrank ℝ I.V)) ℝ :=
      fun y i j => e0 (nodeEChart B b x₀ y (Pi.single j (1 : ℝ))) i
    have hM_cd : ContDiffOn ℝ ∞ (fun y i j => M y i j) U := by
      rw [contDiffOn_pi]; intro i; rw [contDiffOn_pi]; intro j
      exact ((ContinuousLinearMap.proj (R := ℝ) i).comp e0.toLinearMap.toContinuousLinearMap).contDiff.comp_contDiffOn
        (hE_cd.clm_apply contDiffOn_const)
    have hM_mul : ∀ y ∈ U, ∀ w, (M y).mulVec w = e0 (nodeEChart B b x₀ y w) := by
      intro y _ w
      have hw : w = ∑ j, w j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      conv_rhs => rw [hw, map_sum, map_sum]
      ext i; simp [Matrix.mulVec, dotProduct, M, mul_comm]
    have hM_det : ∀ y ∈ U, (M y).det ≠ 0 := by
      intro y hy
      have hinj : Function.Injective (M y).mulVec := fun w₁ w₂ h12 => by
        rw [hM_mul y hy w₁, hM_mul y hy w₂] at h12
        have := congrArg (nodeEChartInv B b x₀ y) (e0.injective h12)
        simpa [nodeEChartInv_comp_nodeEChart B b x₀ (hx₀ y hy)] using this
      by_contra h0
      obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
      exact hv_ne (hinj (by simpa [Matrix.mulVec_zero] using hv0))
    have hMinv_cd := contDiffOn_matrix_inv hM_cd hM_det
    rw [contDiffOn_clm_apply]; intro v; rw [contDiffOn_pi]; intro i
    have hprod : ContDiffOn ℝ ∞ (fun y => ((M y)⁻¹).mulVec (e0 v) i) U := by
      simp only [Matrix.mulVec, dotProduct]
      exact ContDiffOn.sum fun j _ =>
        (contDiffOn_pi.mp (contDiffOn_pi.mp hMinv_cd i) j).mul contDiffOn_const
    refine hprod.congr fun y hy => ?_
    have h1 : (M y).mulVec (nodeEChartInv B b x₀ y v) = e0 v := by
      rw [hM_mul y hy, nodeEChart_comp_nodeEChartInv B b x₀ (hx₀ y hy)]
    have h2 : ((M y)⁻¹).mulVec (e0 v) = nodeEChartInv B b x₀ y v := by
      rw [← h1, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hM_det y hy)), Matrix.one_mulVec]
    exact (congrFun h2 i).symm
  have hJc_cd : ContDiffOn ℝ ∞ (chartJ I.J χ) χ.target :=
    chartJ_contDiffOn I.J χ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀)
  have huh_maps : MapsTo (nodeUh B b x₀) U χ.target := fun y hy => χ.map_source (hx₀ y hy)
  have hR0_cd : ContDiffOn ℝ ∞ (nodeR0 B b x₀) U := by
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (nodeUh B b x₀)) U := huh_cd.fderiv_of_isOpen hU (by simp)
    exact contDiffOn_const.smul ((hfd.clm_apply contDiffOn_const).add
      ((hJc_cd.comp huh_cd huh_maps).clm_apply (hfd.clm_apply contDiffOn_const)))
  have hDpt_open : IsOpen (nodePTDom g x₀) := nodePTDom_isOpen x₀ hg
  have hPT_cd := nodeChartPT_contDiffOn x₀ hg
  intro i j m
  let ej : Fin (Module.finrank ℝ I.V) → ℝ := Pi.single j (1 : ℝ)
  have hdiag_maps : MapsTo (fun y => (nodeUh B b x₀ y, nodeUh B b x₀ y)) U (nodePTDom g x₀) := by
    intro y hy
    refine ⟨⟨huh_maps hy, huh_maps hy⟩, ?_⟩
    change (χ.symm (χ (nodeBaseX B b y)), χ.symm (χ (nodeBaseX B b y))) ∈ g.tube.target
    rw [χ.left_inv (hx₀ y hy)]
    have h0 := (hg.2.2.2.1.2.2.2.2.2.1 (nodeBaseX B b y))
    simpa [h0.2.1] using (hg.2.2.2.1.2.2.2.2.2.2.1 _ h0.1).1
  have hPT_fd : ContDiffOn ℝ ∞
      (fun q : I.V × I.V => fderiv ℝ (fun q' : I.V × I.V => nodeChartPT g x₀ q'.1 q'.2) q)
      (nodePTDom g x₀) :=
    hPT_cd.fderiv_of_isOpen hDpt_open (by simp)
  have hterm1 : ContDiffOn ℝ ∞ (fun y =>
      fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q (nodeR0 B b x₀ y))
        (nodeUh B b x₀ y) (nodeEChart B b x₀ y ej)) U := by
    have hsm1 : ContDiffOn ℝ ∞ (fun y =>
        (fderiv ℝ (fun q' : I.V × I.V => nodeChartPT g x₀ q'.1 q'.2)
          (nodeUh B b x₀ y, nodeUh B b x₀ y) (0, nodeEChart B b x₀ y ej)) (nodeR0 B b x₀ y)) U :=
      ((hPT_fd.comp (huh_cd.prod huh_cd) hdiag_maps).clm_apply
        (contDiffOn_const.prod (hE_cd.clm_apply contDiffOn_const))).clm_apply hR0_cd
    refine hsm1.congr fun y hy => ?_
    have hpt_d : DifferentiableAt ℝ (fun q' : I.V × I.V => nodeChartPT g x₀ q'.1 q'.2)
        (nodeUh B b x₀ y, nodeUh B b x₀ y) :=
      (hPT_cd.contDiffAt (hDpt_open.mem_nhds (hdiag_maps hy))).differentiableAt (by simp)
    have hcomp_d : HasFDerivAt (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q)
        ((fderiv ℝ (fun q' : I.V × I.V => nodeChartPT g x₀ q'.1 q'.2)
          (nodeUh B b x₀ y, nodeUh B b x₀ y)).comp (ContinuousLinearMap.inr ℝ I.V I.V))
        (nodeUh B b x₀ y) :=
      hpt_d.hasFDerivAt.comp (nodeUh B b x₀ y)
        ((hasFDerivAt_const (nodeUh B b x₀ y) (nodeUh B b x₀ y)).prod (hasFDerivAt_id _))
    have hclm := (hcomp_d.clm_apply (hasFDerivAt_const (nodeR0 B b x₀ y) (nodeUh B b x₀ y))).fderiv
    simpa using congrArg (fun L : I.V →L[ℝ] I.V => L (nodeEChart B b x₀ y ej)) hclm
  have hE_fd : ContDiffOn ℝ ∞ (fderiv ℝ (nodeEChart B b x₀)) U :=
    hE_cd.fderiv_of_isOpen hU (by simp)
  have hJc_fd : ContDiffOn ℝ ∞ (fderiv ℝ (chartJ I.J χ)) χ.target :=
    hJc_cd.fderiv_of_isOpen χ.open_target (by simp)
  have huh_fd : ContDiffOn ℝ ∞ (fderiv ℝ (nodeUh B b x₀)) U :=
    huh_cd.fderiv_of_isOpen hU (by simp)
  have hterm2 : ContDiffOn ℝ ∞ (fun y =>
      (1 / 2 : ℝ) •
        (fderiv ℝ (nodeEChart B b x₀) y (planeDir 0) ej +
          chartJ I.J χ (nodeUh B b x₀ y) (fderiv ℝ (nodeEChart B b x₀) y (planeDir 1) ej) +
          fderiv ℝ (chartJ I.J χ) (nodeUh B b x₀ y) (nodeEChart B b x₀ y ej)
            (fderiv ℝ (nodeUh B b x₀) y (planeDir 1)))) U :=
    contDiffOn_const.smul
      ((((hE_fd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).add
        ((hJc_cd.comp huh_cd huh_maps).clm_apply
          ((hE_fd.clm_apply contDiffOn_const).clm_apply contDiffOn_const))).add
        (((hJc_fd.comp huh_cd huh_maps).clm_apply (hE_cd.clm_apply contDiffOn_const)).clm_apply
          (huh_fd.clm_apply contDiffOn_const)))
  have hall : ContDiffOn ℝ ∞ (fun y => nodeBMat B b x₀ g y i j) U :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (Module.finrank ℝ I.V) => ℝ) i).contDiff.comp_contDiffOn
      (hEinv_cd.clm_apply (hterm1.add hterm2))).congr fun _ _ => rfl
  exact hall.of_le (WithTop.coe_le_coe.mpr le_top)

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
