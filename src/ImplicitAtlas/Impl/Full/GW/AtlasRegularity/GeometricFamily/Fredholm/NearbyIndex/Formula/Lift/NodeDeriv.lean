import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift.NodeDerivEq

/-!
# Pointwise Linearized PDE Near an Unsmoothed Node

Differentiates the chart-coordinate residual identity `NodeDerivEq.nodeResidual_eq_rhs` at `s = 0`
to prove `(nodeOp B b x₀ g).applySmooth (coordField g w p B x b) y = coordForm g w p B ((w.f p).D x) b y`
at every regular point `y ∈ U` mapping into `g.c.middle p 1`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.GW.AtlasFamily.FredholmParts.Index.FormulaParts
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift

variable {I : Context}

/-- Pointwise linearized PDE at any regular point `y ∈ U` mapping into `g.c.middle p 1`,
assuming `coordField g w p B x b` is `C^2` at `y`. -/
theorem nodeOp_applySmooth_eq {g : G I} {w : W g} (hg : g.Good) {p : g.D.P} (hp : p ∈ g.D.Ω)
    (heq : w.EquationAt p)
    {r_emb : ℝ} (hr_emb : 0 < r_emb) (hdom_ball : ∀ ξ : (w.f p).X, ‖ξ‖ ≤ r_emb → ξ ∈ w.dom p)
    (B : BundleData I g p) (hsm : FrameSmooth B) (x : (w.f p).X)
    (b : B.A) (x₀ : I.X) {U : Set PlaneCoord} (hU : IsOpen U) (hUt : U ⊆ (B.bundle.S.chart b).target)
    (hx₀ : letI := I.J.ac.manifold; ∀ y' ∈ U, nodeBaseX B b y' ∈ (chartAt I.V x₀).source)
    {y : PlaneCoord} (hy : y ∈ U)
    (hreg : (point g p ((B.bundle.S.chart b).symm y)).val ∈ g.D.reg)
    (hmid : point g p ((B.bundle.S.chart b).symm y) ∈ g.c.middle p 1)
    (hc2 : ContDiffAt ℝ 2 (coordField g w p B x b) y) :
    (nodeOp B b x₀ g).applySmooth (coordField g w p B x b) y =
      coordForm g w p B ((w.f p).D x) b y := by
  letI := I.J.ac.manifold
  haveI : FiniteDimensional ℝ I.V := I.J.ac.finite
  let χ := chartAt I.V x₀
  let u := coordField g w p B x b
  let Jc := chartJ I.J χ
  let wh : PlaneCoord → I.V := fun y' => nodeEChart B b x₀ y' (u y')
  let Uf := nodeExpUf B x b x₀
  have hE_sm : ContDiffOn ℝ ∞ (nodeEChart B b x₀) U := nodeEChart_contDiffOn B b x₀ hsm hU hUt hx₀
  have hH0 := nodeExpH_zero B x b hg
  have hUf_c2 := nodeExpUf_contDiffAt B x b x₀ hg hsm hU hUt hx₀ hy hc2
  have hUf_deriv0 : ∀ y' ∈ U, HasDerivAt (fun s : ℝ => Uf (s, y')) (wh y') 0 := fun y' hy' =>
    nodeExpUf_hasDerivAt_zero B x b x₀ hg (hx₀ y' hy')
  have hslice : ∀ d : Fin 2, HasDerivAt
      (fun s => fderiv ℝ (fun y' => Uf (s, y')) y (planeDir d))
      (fderiv ℝ wh y (planeDir d)) 0 := fun d => by
    have h := hasDerivAt_slice_plane hUf_c2 (planeDir d)
    have heq_wh : (fun y' => deriv (fun s => Uf (s, y')) 0) =ᶠ[𝓝 y] wh :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun y' hy' => (hUf_deriv0 y' hy').deriv
    rwa [heq_wh.fderiv_eq] at h
  set zN := (B.bundle.S.chart b).symm y
  set zz := toRiem g p zN
  set d₀ : ℂ := mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ)
    (fun u' => toRiem g p ((B.bundle.S.chart b).symm u')) y (planeDir 0)
  let dχ_y : I.V →L[ℝ] I.V := mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)
  have hLHS : HasDerivAt
      (fun s : ℝ => dχ_y (w.form p ((w.f p).F (s • x)) zz d₀))
      (dχ_y (w.form p ((w.f p).D x) zz d₀)) 0 :=
    dχ_y.hasFDerivAt.comp_hasDerivAt 0 (heq.2.2.2 x zz (by rwa [← point_eq_norm_nu]) d₀)
  let res : ℝ → I.V := fun s =>
    (1 / 2 : ℝ) • (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 0) +
      Jc (Uf (s, y)) (fderiv ℝ (fun y' => Uf (s, y')) y (planeDir 1)))
  have hEq_nhds := nodeResidual_eq_rhs hg hp heq hr_emb hdom_ball B hsm x b x₀ hU hUt hx₀ hy hreg hmid hc2
  have hUh_tgt : nodeUh B b x₀ y ∈ χ.target := χ.map_source (hx₀ y hy)
  have hJc_d : DifferentiableAt ℝ Jc (nodeUh B b x₀ y) :=
    ((chartJ_contDiffOn I.J χ (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, I.V)) x₀)).contDiffAt
      (χ.open_target.mem_nhds hUh_tgt)).differentiableAt (by simp)
  have hUf_s : HasDerivAt (fun s => Uf (s, y)) (wh y) 0 := hUf_deriv0 y hy
  have hUf0 : Uf (0, y) = nodeUh B b x₀ y := by simp [Uf, nodeExpUf, hH0 y, nodeUh]
  have hJc_s : HasDerivAt (fun s => Jc (Uf (s, y))) (fderiv ℝ Jc (nodeUh B b x₀ y) (wh y)) 0 := by
    have h : HasFDerivAt Jc (fderiv ℝ Jc (nodeUh B b x₀ y)) (Uf (0, y)) := by
      rw [hUf0]; exact hJc_d.hasFDerivAt
    exact h.comp_hasDerivAt 0 hUf_s
  have hres_d : HasDerivAt res
      ((1 / 2 : ℝ) • (fderiv ℝ wh y (planeDir 0) +
        (fderiv ℝ Jc (nodeUh B b x₀ y) (wh y) (fderiv ℝ (nodeUh B b x₀) y (planeDir 1)) +
          Jc (nodeUh B b x₀ y) (fderiv ℝ wh y (planeDir 1))))) 0 := by
    have h1_0 : fderiv ℝ (fun y' => Uf (0, y')) y (planeDir 1) =
        fderiv ℝ (nodeUh B b x₀) y (planeDir 1) := by
      have heq0 : (fun y' => Uf (0, y')) = nodeUh B b x₀ :=
        funext fun y' => by simp [Uf, nodeExpUf, hH0 y', nodeUh]
      rw [heq0]
    have hprod := hJc_s.clm_apply (hslice 1)
    rw [hUf0, h1_0] at hprod
    exact ((hslice 0).add hprod).const_smul (1 / 2 : ℝ)
  have hres0 : res 0 = nodeR0 B b x₀ y := by
    have heq0 : (fun y' => Uf (0, y')) = nodeUh B b x₀ :=
      funext fun y' => by simp [Uf, nodeExpUf, hH0 y', nodeUh]
    simp [res, hUf0, heq0, nodeR0, Jc, χ]
  have hPT_d : DifferentiableAt ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q) (nodeUh B b x₀ y) := by
    have hmem : (nodeUh B b x₀ y, nodeUh B b x₀ y) ∈ nodePTDom g x₀ := by
      refine ⟨⟨hUh_tgt, hUh_tgt⟩, ?_⟩
      change (χ.symm (χ (nodeBaseX B b y)), χ.symm (χ (nodeBaseX B b y))) ∈ g.tube.target
      rw [χ.left_inv (hx₀ y hy)]
      have h0 := hg.2.2.2.1.2.2.2.2.2.1 (nodeBaseX B b y)
      simpa [h0.2.1] using (hg.2.2.2.1.2.2.2.2.2.2.1 _ h0.1).1
    have hjoint := ((nodeChartPT_contDiffOn x₀ hg).contDiffAt
      ((nodePTDom_isOpen x₀ hg).mem_nhds hmem)).differentiableAt (by simp)
    exact hjoint.comp (nodeUh B b x₀ y) ((differentiableAt_const _).prod differentiableAt_id)
  have hPT_s : HasDerivAt (fun s => nodeChartPT g x₀ (nodeUh B b x₀ y) (Uf (s, y)))
      (fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q) (nodeUh B b x₀ y) (wh y)) 0 := by
    have h : HasFDerivAt (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q)
        (fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q) (nodeUh B b x₀ y)) (Uf (0, y)) := by
      rw [hUf0]; exact hPT_d.hasFDerivAt
    exact h.comp_hasDerivAt 0 hUf_s
  have hRHS := hPT_s.clm_apply hres_d
  rw [hUf0, hres0] at hRHS
  have heq_deriv := (hLHS.congr_of_eventuallyEq hEq_nhds.symm).unique hRHS
  rw [nodeChartPT_self x₀ hg hUh_tgt] at heq_deriv
  have hwh_fd : ∀ d : Fin 2, fderiv ℝ wh y (planeDir d) =
      fderiv ℝ (nodeEChart B b x₀) y (planeDir d) (u y) +
        nodeEChart B b x₀ y (fderiv ℝ u y (planeDir d)) := fun d => by
    have hE_d := ((hE_sm.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)).hasFDerivAt
    have hu_d := (hc2.differentiableAt (by norm_num)).hasFDerivAt
    simpa [add_comm] using
      congrArg (fun L : PlaneCoord →L[ℝ] I.V => L (planeDir d)) (hE_d.clm_apply hu_d).fderiv
  have hpt_apply : fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q)
      (nodeUh B b x₀ y) (wh y) (nodeR0 B b x₀ y) =
      fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q (nodeR0 B b x₀ y))
        (nodeUh B b x₀ y) (wh y) := by
    have h := (hPT_d.hasFDerivAt.clm_apply (hasFDerivAt_const (nodeR0 B b x₀ y) (nodeUh B b x₀ y))).fderiv
    simpa using (congrArg (fun L : I.V →L[ℝ] I.V => L (wh y)) h).symm
  have hform_eq : coordForm g w p B ((w.f p).D x) b y =
      nodeEChartInv B b x₀ y (dχ_y (w.form p ((w.f p).D x) zz d₀)) := by
    unfold coordForm nodeEChartInv
    have hχ_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (χ.open_source.mem_nhds (hx₀ y hy))
    have hχs_md : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (nodeUh B b x₀ y) :=
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, I.V)) (x := x₀) (n := ∞)).mdifferentiableOn (by simp)).mdifferentiableAt
        (χ.open_target.mem_nhds hUh_tgt)
    have hev : (χ.symm ∘ χ) =ᶠ[𝓝 (nodeBaseX B b y)] id :=
      Filter.eventually_of_mem (χ.open_source.mem_nhds (hx₀ y hy)) fun q hq => χ.left_inv hq
    have hcomp : (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (nodeUh B b x₀ y)).comp
        (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, I.V) (nodeBaseX B b y)) := by
      have h1 : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ((↑χ.symm : I.V → I.X) ∘ (↑χ : I.X → I.V)) (nodeBaseX B b y) =
          (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ.symm (nodeUh B b x₀ y)).comp
            (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) χ (nodeBaseX B b y)) :=
        mfderiv_comp (nodeBaseX B b y) hχs_md hχ_md
      rw [hev.mfderiv_eq, mfderiv_id] at h1
      exact h1.symm
    have hid := congrArg (fun L : TangentSpace 𝓘(ℝ, I.V) (nodeBaseX B b y) →L[ℝ] _ =>
      L (w.form p ((w.f p).D x) zz d₀)) hcomp
    simpa [ContinuousLinearMap.coe_comp', Function.comp_apply, zz, zN, d₀, dχ_y] using
      congrArg (B.e b zN).symm hid.symm
  have hB_mul : (nodeBMat B b x₀ g y).mulVec (u y) =
      nodeEChartInv B b x₀ y
        (fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q (nodeR0 B b x₀ y))
            (nodeUh B b x₀ y) (wh y) +
          (1 / 2 : ℝ) •
            (fderiv ℝ (nodeEChart B b x₀) y (planeDir 0) (u y) +
              Jc (nodeUh B b x₀ y) (fderiv ℝ (nodeEChart B b x₀) y (planeDir 1) (u y)) +
              fderiv ℝ Jc (nodeUh B b x₀ y) (wh y) (fderiv ℝ (nodeUh B b x₀) y (planeDir 1)))) := by
    let linB : (Fin (Module.finrank ℝ I.V) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ I.V) → ℝ) :=
      (nodeEChartInv B b x₀ y).toLinearMap.comp
        (((fderiv ℝ (fun q => nodeChartPT g x₀ (nodeUh B b x₀ y) q (nodeR0 B b x₀ y))
              (nodeUh B b x₀ y)).comp (nodeEChart B b x₀ y)).toLinearMap +
          (1 / 2 : ℝ) •
            ((fderiv ℝ (nodeEChart B b x₀) y (planeDir 0)).toLinearMap +
              ((Jc (nodeUh B b x₀ y)).comp (fderiv ℝ (nodeEChart B b x₀) y (planeDir 1))).toLinearMap +
              ((ContinuousLinearMap.apply ℝ I.V (fderiv ℝ (nodeUh B b x₀) y (planeDir 1))).comp
                ((fderiv ℝ Jc (nodeUh B b x₀ y)).comp (nodeEChart B b x₀ y))).toLinearMap))
    have hu_exp : u y = ∑ j, u y j • (Pi.single j (1 : ℝ) : Fin (Module.finrank ℝ I.V) → ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    change (nodeBMat B b x₀ g y).mulVec (u y) = linB (u y)
    conv_rhs => rw [hu_exp, map_sum]
    ext i
    simp only [Matrix.mulVec, dotProduct, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  change (nodeOp B b x₀ g).applySmooth u y = coordForm g w p B ((w.f p).D x) b y
  rw [hform_eq, heq_deriv, hpt_apply, hwh_fd 0, hwh_fd 1]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  unfold ChartFirstOrder.applySmooth ChartFirstOrder.onJet nodeOp
  simp only [Fin.sum_univ_two, h10, ↓reduceIte, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, hB_mul]
  simp only [map_add, map_smul, smul_add, Jc, χ]
  rw [nodeEChartInv_comp_nodeEChart B b x₀ (hx₀ y hy) (fderiv ℝ u y (planeDir 0)),
    nodeEChartInv_chartJ B b x₀ (hUt hy) (hx₀ y hy) (fderiv ℝ u y (planeDir 1))]
  module

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Fredholm.NearbyIndex.Formula.Lift
end
