import ImplicitAtlas.Specs.Full.DM.CurveFamilyData
import ImplicitAtlas.Specs.Full.DM.ForgetStabilize
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality.ProductCharts.Basic
import ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence.MatchedCharts.LocalProduct

/-!
# Local normalization coordinate of a product chart at a smooth point of a nodal fibre

At a smooth point `x ∉ nodes` of the central fibre, a holomorphic product chart
`(W, φ, ψ)` of `F` induces a local biholomorphism from a disc of the normalization surface
`(F.geom.norm b).surface` to `ℂ`: the map `φ ∘ ν` has nonzero derivative at a preimage of `x`.
This is the nodal analogue of `exists_fibre_coordinate`, localized at a smooth point.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric

namespace ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Smooth.Universality

variable {g n : ℕ}

/-- Value form of the identification of the complex derivative with the derivative in the chart. -/
private lemma mfderiv_eq_fderiv_chart {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {T : Type} [TopologicalSpace T] [ChartedSpace E T] {f : T → ℂ} {q : T}
    (hf : MDifferentiableAt 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q) (u : E) :
    (mfderiv 𝓘(ℂ, E) 𝓘(ℂ, ℂ) f q u : ℂ) =
      fderiv ℂ (fun w => f ((chartAt E q).symm w)) (chartAt E q q) u := by
  rw [hf.mfderiv]
  simp [writtenInExtChartAt, extChartAt, Function.comp_def]
  rfl

/-- Local normalization parametrization of a product chart at a smooth point of the fibre. -/
theorem exists_local_normalization_param :
    ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B)
      (r : ℝ) (V : Set F.B) (W : Set F.T) (φ : F.T → ℂ) (ψ : ℂ → F.B → F.T),
      0 < r → IsOpen V → b ∈ V → IsOpen W →
      ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W →
      ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) →
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ V,
        ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) →
      (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y) →
      ∀ (x : (F.obj b).val.curve.C), x ∉ (F.obj b).val.curve.nodes →
      ψ 0 b = (F.realise b x).val →
      ∃ (D : Set ℂ) (u₀ : (F.geom.norm b).surface.carrier)
        (γ : ℂ → (F.geom.norm b).surface.carrier),
        IsOpen D ∧ 0 ∈ D ∧ D ⊆ Metric.ball (0 : ℂ) r ∧
        ((F.geom.norm b).ν u₀).val = (F.realise b x).val ∧
        γ 0 = u₀ ∧
        ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ D ∧
        (∀ z ∈ D, ((F.geom.norm b).ν (γ z)).val = ψ z b) ∧
        (∀ z ∈ D, ((F.geom.norm b).ν (γ z)).val ∈
          F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)) := by
  intro g n F b r V W φ ψ hr hV hbV hW hφ hψ h1 h2 x hx hx1
  classical
  let α : (F.geom.norm b).surface.carrier → F.T := fun u => ((F.geom.norm b).ν u).val
  have hα : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α := F.holNorm b
  obtain ⟨z₀, hz₀⟩ := (F.obj b).val.curve.ν_surjective x
  let u₀ : (F.geom.norm b).surface.carrier := F.norm b z₀
  have hu₀ : α u₀ = (F.realise b x).val := by
    have d := congrArg Subtype.val (F.descent b z₀)
    simp only at d
    rw [hz₀] at d
    exact d.symm
  have hxW : (F.realise b x).val ∈ W := by
    rw [← hx1]
    exact (h1 0 (Metric.mem_ball_self hr) b hbV).1
  have hαu₀W : α u₀ ∈ W := by rw [hu₀]; exact hxW
  have hαu₀_smooth : α u₀ ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
    rw [hu₀]
    exact (mem_smoothLocus_iff_not_mem_nodes F b x).2 hx
  -- chart of the normalization surface at `u₀`
  let χ : PartialHomeomorph (F.geom.norm b).surface.carrier ℂ := chartAt ℂ u₀
  let w₀ : ℂ := χ u₀
  have hwu : χ.symm w₀ = u₀ := χ.left_inv (mem_chart_source ℂ u₀)
  have hw₀src : u₀ ∈ χ.source := mem_chart_source ℂ u₀
  have hw₀tgt : w₀ ∈ χ.target := χ.map_source hw₀src
  have hχs_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm w₀ :=
    (contMDiffOn_chart_symm (x := u₀)).contMDiffAt (χ.open_target.mem_nhds hw₀tgt)
  have hχ_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ u₀ :=
    (contMDiffOn_chart (x := u₀)).contMDiffAt (χ.open_source.mem_nhds hw₀src)
  have hφ_at : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ (α u₀) :=
    hφ.contMDiffAt (hW.mem_nhds hαu₀W)
  have hα_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α u₀ := hα u₀
  have hαd : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) α u₀ :=
    hα_at.mdifferentiableAt le_top
  have hφ_at_md : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ (α u₀) :=
    hφ_at.mdifferentiableAt le_top
  have hproj_at : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
      F.F.proj (α u₀) := (F.hol (α u₀)).mdifferentiableAt le_top
  -- the function `φ ∘ ν` in the chart at `u₀`
  let ΦF : (F.geom.norm b).surface.carrier → ℂ := fun u => φ (α u)
  let gfun : ℂ → ℂ := fun w => φ (α (χ.symm w))
  have hΦF_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ΦF u₀ := by
    have h := hφ_at.comp u₀ hα_at
    simpa [ΦF, Function.comp_def] using h
  have hα_at' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω α (χ.symm w₀) := by
    rw [hwu]; exact hα_at
  have hφ_at' : ContMDiffAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ (α (χ.symm w₀)) := by
    rw [hwu]; exact hφ_at
  have hgfun_cd : ContDiffAt ℂ ω gfun w₀ := by
    have h : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω gfun w₀ := by
      have h2' : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω (fun w => α (χ.symm w)) w₀ := by
        have h := hα_at'.comp w₀ hχs_at
        simpa [Function.comp_def] using h
      have h := hφ_at'.comp w₀ h2'
      simpa [gfun, Function.comp_def] using h
    exact contMDiffAt_iff_contDiffAt.1 h
  -- derivatives
  let Dp : TotalModel g n →L[ℂ] BaseModel g n :=
    mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (α u₀)
  let Dα : ℂ →L[ℂ] TotalModel g n := mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) α u₀
  let Dφ : TotalModel g n →L[ℂ] ℂ := mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ (α u₀)
  have hDp_surj : Function.Surjective Dp := by
    intro v
    obtain ⟨u, hu⟩ := hαu₀_smooth v
    refine ⟨u, ?_⟩
    show (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (α u₀)) u = v
    rw [← mfderiv_real_apply' hproj_at u]
    exact hu
  have hDα_inj : Function.Injective Dα := by
    intro v w hvw
    have himm := (F.geom.norm b).immersion u₀
    change Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) α u₀) at himm
    apply himm
    show (show TotalModel g n from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) α u₀ v) =
      (show TotalModel g n from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g n) α u₀ w)
    rw [mfderiv_real_apply' hαd v, mfderiv_real_apply' hαd w]
    exact hvw
  have hDpDα : ∀ v : ℂ, Dp (Dα v) = 0 := by
    intro v
    have hcomp : (F.F.proj ∘ α) = fun _ => b := by
      funext u
      exact ((F.geom.norm b).ν u).2
    have h := mfderiv_comp u₀ hproj_at hαd
    rw [hcomp, mfderiv_const] at h
    exact (DFunLike.congr_fun h v).symm
  -- the vertical chart direction
  let ψb : ℂ → F.T := fun z => ψ z b
  have hψb_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω ψb 0 := by
    have hmem0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr
    have hpairmem : (0, b) ∈ Metric.ball (0 : ℂ) r ×ˢ V := ⟨hmem0, hbV⟩
    have h0 : ContMDiffAt (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
        (fun p : ℂ × F.B => ψ p.1 p.2) (0, b) :=
      hψ.contMDiffAt ((Metric.isOpen_ball.prod hV).mem_nhds hpairmem)
    have hpair : ContMDiffAt 𝓘(ℂ, ℂ) (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) ω
        (fun z : ℂ => (z, b)) 0 :=
      contMDiffAt_id.prod_mk contMDiffAt_const
    have h2 := h0.comp 0 hpair
    simpa [ψb, Function.comp_def] using h2
  have hψb_d : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ψb 0 :=
    hψb_at.mdifferentiableAt le_top
  have hψb0 : ψb 0 = α u₀ := by
    show ψ 0 b = α u₀
    rw [hx1, hu₀]
  have hproj_at' : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n)
      F.F.proj (ψb 0) := by rw [hψb0]; exact hproj_at
  have hφ_at_md' : MDifferentiableAt 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ (ψb 0) := by
    rw [hψb0]; exact hφ_at_md
  let Dψ : ℂ →L[ℂ] TotalModel g n :=
    mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ψb 0
  have hDpDψ : ∀ v : ℂ, Dp (Dψ v) = 0 := by
    intro v
    have hcomp : (F.F.proj ∘ ψb) =ᶠ[𝓝 0] fun _ => b := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact (h1 z hz b hbV).2.1
    have h := mfderiv_comp 0 hproj_at' hψb_d
    rw [hcomp.mfderiv_eq, mfderiv_const] at h
    have h2 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, BaseModel g n) F.F.proj (ψb 0))
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ψb 0) v) = 0 :=
      (congrArg (fun L : ℂ →L[ℂ] BaseModel g n => L v) h).symm
    rw [hψb0] at h2
    show Dp (Dψ v) = 0
    exact h2
  have hDφDψ : Dφ (Dψ ((1 : ℂ) : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ))) = 1 := by
    have hcomp : (φ ∘ ψb) =ᶠ[𝓝 0] id := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr)] with z hz
      exact (h1 z hz b hbV).2.2
    have h := mfderiv_comp 0 hφ_at_md' hψb_d
    rw [hcomp.mfderiv_eq, mfderiv_id] at h
    let t0 : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) := ((1 : ℂ) : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ))
    have h2 := congrArg (fun L : TangentSpace 𝓘(ℂ, ℂ) (0 : ℂ) →L[ℂ]
        TangentSpace 𝓘(ℂ, ℂ) (φ (ψb 0)) => L t0) h
    have h3 : (mfderiv 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) φ (ψb 0))
        ((mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ψb 0) t0) = t0 := h2.symm
    rw [hψb0] at h3
    show Dφ (Dψ t0) = 1
    exact h3
  have hDψ1_ne : Dψ (1 : ℂ) ≠ 0 := by
    intro h
    rw [h, map_zero] at hDφDψ
    exact zero_ne_one hDφDψ
  have hkerdim : Module.finrank ℂ (LinearMap.ker Dp.toLinearMap) = 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker Dp.toLinearMap
    have hrange : LinearMap.range Dp.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr hDp_surj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at h
    omega
  have hDφ_ker : ∀ v : TotalModel g n, Dp v = 0 → Dφ v = 0 → v = 0 := by
    intro v hv hv'
    have hkne : (⟨Dψ (1 : ℂ), hDpDψ (1 : ℂ)⟩ : LinearMap.ker Dp.toLinearMap) ≠ 0 := by
      intro h
      exact hDψ1_ne (congrArg Subtype.val h)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero'
      (⟨Dψ (1 : ℂ), hDpDψ (1 : ℂ)⟩ : LinearMap.ker Dp.toLinearMap) hkne).1 hkerdim ⟨v, hv⟩
    have hvc : v = c • Dψ (1 : ℂ) := (congrArg Subtype.val hc).symm
    have hc0 : c = 0 := by
      have h := congrArg Dφ hvc
      rw [hv', map_smul, hDφDψ, smul_eq_mul, mul_one] at h
      exact h.symm
    rw [hvc, hc0, zero_smul]
  have hΦF_inj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ΦF u₀) := by
    have hmf : mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ΦF u₀ = Dφ.comp Dα :=
      mfderiv_comp u₀ hφ_at_md hαd
    rw [hmf]
    intro v w hvw
    have hvw' : Dφ (Dα v) = Dφ (Dα w) := hvw
    have h0 : Dφ (Dα (v - w)) = 0 := by
      rw [map_sub, map_sub, hvw', sub_self]
    have h1 : Dα (v - w) = 0 := hDφ_ker _ (hDpDα (v - w)) h0
    have h2 : Dα (v - w) = Dα 0 := by rw [h1, map_zero]
    exact sub_eq_zero.mp (hDα_inj h2)
  have hΦF_d : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ΦF u₀ := hΦF_at.mdifferentiableAt le_top
  have hfd_inj : Function.Injective (fderiv ℂ gfun w₀) := by
    have hχs_d : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) χ.symm w₀ :=
      hχs_at.mdifferentiableAt le_top
    have hχ_d : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) χ (χ.symm w₀) := by
      rw [hwu]; exact hχ_at.mdifferentiableAt le_top
    have hχs_inj : Function.Injective (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) χ.symm w₀) := by
      intro v w hvw
      have heq : (χ ∘ χ.symm) =ᶠ[𝓝 w₀] id := by
        filter_upwards [χ.open_target.mem_nhds hw₀tgt] with z hz
        exact χ.right_inv hz
      have hcomp := mfderiv_comp w₀ hχ_d hχs_d
      rw [heq.mfderiv_eq, mfderiv_id] at hcomp
      have hL : ∀ u : ℂ,
          (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) χ (χ.symm w₀))
            (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) χ.symm w₀ u) = u := by
        intro u
        have h := DFunLike.congr_fun hcomp u
        simpa using h.symm
      have h1 := hL v
      have h2 := hL w
      rw [hvw] at h1
      exact h1.symm.trans h2
    have heq : (fderiv ℂ gfun w₀ : ℂ → ℂ) =
        (mfderiv 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ΦF u₀ : ℂ → ℂ) := by
      funext v
      exact (mfderiv_eq_fderiv_chart (f := ΦF) (q := u₀) hΦF_d v).symm
    rw [heq]
    exact hΦF_inj
  -- the analytic local inverse of `gfun`
  have hdim : Module.finrank ℂ ℂ = Module.finrank ℂ ℂ := rfl
  let eLin : ℂ ≃ₗ[ℂ] ℂ :=
    LinearMap.linearEquivOfInjective (fderiv ℂ gfun w₀).toLinearMap hfd_inj hdim
  let eL : ℂ ≃L[ℂ] ℂ := eLin.toContinuousLinearEquiv
  have heL : (eL : ℂ →L[ℂ] ℂ) = fderiv ℂ gfun w₀ := by
    ext v
    rfl
  have hgfun_d : DifferentiableAt ℂ gfun w₀ := hgfun_cd.differentiableAt le_top
  have hGd : HasFDerivAt gfun (eL : ℂ →L[ℂ] ℂ) w₀ := by
    rw [heL]
    exact hgfun_d.hasFDerivAt
  obtain ⟨Φ, hw₀Φ, hΦeq, hΦG, hΦsymm⟩ := exists_analytic_chart gfun w₀ hgfun_cd eL hGd
  have hΦ0 : Φ w₀ = 0 := by
    rw [hΦeq w₀]
    show φ (α (χ.symm w₀)) = 0
    rw [hwu]
    have h := (h1 0 (Metric.mem_ball_self hr) b hbV).2.2
    rw [hx1] at h
    rw [hu₀]
    exact h
  have hΦsymm0 : Φ.symm 0 = w₀ := by
    rw [← hΦ0]
    exact Φ.left_inv hw₀Φ
  have h0tgt : (0 : ℂ) ∈ Φ.target := by
    rw [← hΦ0]
    exact Φ.map_source hw₀Φ
  -- the candidate local section
  let γ : ℂ → (F.geom.norm b).surface.carrier := fun z => χ.symm (Φ.symm z)
  let D₁ : Set ℂ := Φ.target ∩ Φ.symm ⁻¹' χ.target
  have hD₁ : IsOpen D₁ := Φ.isOpen_inter_preimage_symm χ.open_target
  have h0D₁ : (0 : ℂ) ∈ D₁ := by
    refine ⟨h0tgt, ?_⟩
    show Φ.symm 0 ∈ χ.target
    rw [hΦsymm0]
    exact hw₀tgt
  have hγ_cmd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω γ D₁ := by
    have hsymm_cmd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ.symm Φ.target := by
      rw [contMDiffOn_iff_contDiffOn]
      exact fun z hz => (hΦsymm z hz).contDiffWithinAt
    have hχs_cmd : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω χ.symm χ.target :=
      contMDiffOn_chart_symm
    have hsymm_cmd' : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω Φ.symm D₁ :=
      hsymm_cmd.mono inter_subset_left
    exact hχs_cmd.comp hsymm_cmd' fun z hz => hz.2
  have hγφ : ∀ z ∈ D₁, φ (α (γ z)) = z := by
    intro z hz
    have h := hΦeq (Φ.symm z)
    have h2 : Φ (Φ.symm z) = z := Φ.right_inv hz.1
    show gfun (Φ.symm z) = z
    rw [← h]
    exact h2
  -- shrink so that the chart value stays in `W`, in the smooth locus, and in the disc
  let D₂ : Set ℂ := D₁ ∩ (fun z => α (γ z)) ⁻¹' W
  have hD₂open : IsOpen D₂ := by
    have hcont : ContinuousOn (fun z => α (γ z)) D₁ :=
      hα.continuous.comp_continuousOn hγ_cmd.continuousOn
    exact hcont.isOpen_inter_preimage hD₁ hW
  have h0D₂ : (0 : ℂ) ∈ D₂ := by
    refine ⟨h0D₁, ?_⟩
    show α (γ 0) ∈ W
    have hγ0 : γ 0 = u₀ := by
      show χ.symm (Φ.symm 0) = u₀
      rw [hΦsymm0]
      exact hwu
    rw [hγ0]
    exact hαu₀W
  let D₃ : Set ℂ := D₂ ∩ (fun z => α (γ z)) ⁻¹' F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
  have hD₂subD₁ : D₂ ⊆ D₁ := inter_subset_left
  have hD₃open : IsOpen D₃ := by
    have hγD₂ : ContinuousOn γ D₂ := (hγ_cmd.mono hD₂subD₁).continuousOn
    have hcont : ContinuousOn (fun z => α (γ z)) D₂ :=
      hα.continuous.comp_continuousOn hγD₂
    exact hcont.isOpen_inter_preimage hD₂open F.geom.open_smooth
  have h0D₃ : (0 : ℂ) ∈ D₃ := by
    refine ⟨h0D₂, ?_⟩
    show α (γ 0) ∈ F.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n)
    have hγ0 : γ 0 = u₀ := by
      show χ.symm (Φ.symm 0) = u₀
      rw [hΦsymm0]
      exact hwu
    rw [hγ0]
    exact hαu₀_smooth
  let D : Set ℂ := D₃ ∩ Metric.ball (0 : ℂ) r
  have hDsubD₁ : D ⊆ D₁ := fun z hz => hz.1.1.1
  refine ⟨D, u₀, γ, hD₃open.inter Metric.isOpen_ball, ⟨h0D₃, Metric.mem_ball_self hr⟩,
    inter_subset_right, hu₀, ?_, hγ_cmd.mono hDsubD₁, ?_, ?_⟩
  · show χ.symm (Φ.symm 0) = u₀
    rw [hΦsymm0]
    exact hwu
  · intro z hz
    have hzD₃ := hz.1
    have hzD₂ := hzD₃.1
    have hzD₁ : z ∈ D₁ := hzD₂.1
    have hzW : α (γ z) ∈ W := hzD₂.2
    have h := (h2 (α (γ z)) hzW).2
    have hφ : φ (α (γ z)) = z := hγφ z hzD₁
    have hp : F.F.proj (α (γ z)) = b := ((F.geom.norm b).ν (γ z)).2
    rw [hφ, hp] at h
    exact h.symm
  · intro z hz
    exact hz.1.2


/-- The coordinate change between matched product charts at corresponding smooth points of
isomorphic nodal central fibres is a biholomorphism of open sets of the two discs. -/
theorem centralCoordinateChange_smooth_point :
    ∀ (g n : ℕ) (F : CurveFamilyData g n) (b : F.B)
      (Q : CurveFamilyData g n) (c : Q.B) (e : MarkedCurve.Iso (F.obj b).val (Q.obj c).val)
      (x : (F.obj b).val.curve.C), x ∉ (F.obj b).val.curve.nodes →
      ∀ (r r' : ℝ) (V : Set F.B) (V' : Set Q.B) (W : Set F.T) (W' : Set Q.T)
        (φ : F.T → ℂ) (φ' : Q.T → ℂ)
        (ψ : ℂ → F.B → F.T) (ψ' : ℂ → Q.B → Q.T),
        0 < r → 0 < r' →
        (IsOpen V ∧ b ∈ V ∧ IsOpen W ∧ W ⊆ F.F.proj ⁻¹' V ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ W ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × F.B => ψ p.1 p.2) (Metric.ball (0 : ℂ) r ×ˢ V) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ t ∈ V,
          ψ z t ∈ W ∧ F.F.proj (ψ z t) = t ∧ φ (ψ z t) = z) ∧
        (∀ y ∈ W, φ y ∈ Metric.ball (0 : ℂ) r ∧ ψ (φ y) (F.F.proj y) = y)) →
        (IsOpen V' ∧ c ∈ V' ∧ IsOpen W' ∧ W' ⊆ Q.F.proj ⁻¹' V' ∧
        ContMDiffOn 𝓘(ℂ, TotalModel g n) 𝓘(ℂ, ℂ) ω φ' W' ∧
        ContMDiffOn (𝓘(ℂ, ℂ).prod 𝓘(ℂ, BaseModel g n)) 𝓘(ℂ, TotalModel g n) ω
          (fun p : ℂ × Q.B => ψ' p.1 p.2) (Metric.ball (0 : ℂ) r' ×ˢ V') ∧
        (∀ z ∈ Metric.ball (0 : ℂ) r', ∀ t ∈ V',
          ψ' z t ∈ W' ∧ Q.F.proj (ψ' z t) = t ∧ φ' (ψ' z t) = z) ∧
        (∀ y ∈ W', φ' y ∈ Metric.ball (0 : ℂ) r' ∧ ψ' (φ' y) (Q.F.proj y) = y)) →
        ψ 0 b = (F.realise b x).val →
        ψ' 0 c = (Q.realise c (e.hom x)).val →
        ∃ h : PartialHomeomorph ℂ ℂ, 0 ∈ h.source ∧ h 0 = 0 ∧
          h.source ⊆ Metric.ball (0 : ℂ) r ∧ h.target ⊆ Metric.ball (0 : ℂ) r' ∧
          ContDiffOn ℂ ω h h.source ∧ ContDiffOn ℂ ω h.symm h.target ∧
          ∀ z ∈ h.source, ∀ y : (F.obj b).val.curve.C,
            (F.realise b y).val = ψ z b →
            (Q.realise c (e.hom y)).val = ψ' (h z) c := by
  intro g n F b Q c e x hx r r' V V' W W' φ φ' ψ ψ' hr hr' hF hQ hx1 hx2
  classical
  obtain ⟨hVo, hbV, hWo, hWV, hφ, hψ, h1, h2⟩ := hF
  obtain ⟨hVo', hcV', hWo', hWV', hφ', hψ', h1', h2'⟩ := hQ
  have hxnodes' : e.hom x ∉ (Q.obj c).val.curve.nodes := by
    intro hmem
    exact hx ((e.mem_nodes_iff x).1 hmem)
  obtain ⟨DF, u₀, γF, hDFopen, h0DF, hDFball, hu₀, hγF0, hγF_cmd, hγF_val, hγF_sm⟩ :=
    exists_local_normalization_param g n F b r V W φ ψ hr hVo hbV hWo hφ hψ h1 h2 x hx hx1
  obtain ⟨DQ, u₀', γQ, hDQopen, h0DQ, hDQball, hu₀', hγQ0, hγQ_cmd, hγQ_val, hγQ_sm⟩ :=
    exists_local_normalization_param g n Q c r' V' W' φ' ψ' hr' hVo' hcV' hWo' hφ' hψ' h1' h2'
      (e.hom x) hxnodes' hx2
  let εD : (F.geom.norm b).surface.carrier ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
      (Q.geom.norm c).surface.carrier :=
    ((F.norm b).symm.trans e.lift).trans (Q.norm c)
  let ε : (F.geom.norm b).surface.carrier → (Q.geom.norm c).surface.carrier := εD
  have hε_cmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ε := εD.contMDiff
  have hεs_cmd : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω εD.symm := εD.symm.contMDiff
  have hε_apply : ∀ u : (F.geom.norm b).surface.carrier,
      ε u = Q.norm c (e.lift ((F.norm b).symm u)) := fun u => rfl
  have hε_pt : ∀ u : (F.geom.norm b).surface.carrier,
      ((Q.geom.norm c).ν (ε u)).val =
        (Q.realise c (e.hom ((F.obj b).val.curve.ν ((F.norm b).symm u)))).val := by
    intro u
    have h := congrArg Subtype.val (Q.descent c (e.lift ((F.norm b).symm u)))
    simp only at h
    rw [hε_apply u, ← h, e.hom_ν]
  have hαF_pt : ∀ u : (F.geom.norm b).surface.carrier,
      ((F.geom.norm b).ν u).val =
        (F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm u))).val := by
    intro u
    have h := congrArg Subtype.val (F.descent b ((F.norm b).symm u))
    simp only at h
    rw [Diffeomorph.apply_symm_apply] at h
    exact h.symm
  have hεu₀ : ε u₀ = u₀' := by
    have hxF : (F.obj b).val.curve.ν ((F.norm b).symm u₀) = x := by
      apply (F.realise b).injective
      apply Subtype.ext
      show (F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm u₀))).val =
        (F.realise b x).val
      rw [← hαF_pt u₀, hu₀]
    have hsm : ((Q.geom.norm c).ν (ε u₀)).val ∈
        Q.F.smoothLocus 𝓘(ℝ, BaseModel g n) 𝓘(ℝ, TotalModel g n) := by
      rw [hε_pt u₀, hxF]
      exact (mem_smoothLocus_iff_not_mem_nodes Q c (e.hom x)).2 hxnodes'
    have hν : (Q.geom.norm c).ν (ε u₀) = (Q.geom.norm c).ν u₀' := by
      apply Subtype.ext
      rw [hε_pt u₀, hxF, hu₀']
    exact (Q.geom.norm c).unique_lift _ _ hsm hν
  let hfun : ℂ → ℂ := fun z => φ' (((Q.geom.norm c).ν (ε (γF z))).val)
  let kfun : ℂ → ℂ := fun w => φ (((F.geom.norm b).ν (εD.symm (γQ w))).val)
  have hh0 : hfun 0 = 0 := by
    show φ' (((Q.geom.norm c).ν (ε (γF 0))).val) = 0
    rw [hγF0, hεu₀, hu₀']
    have h := (h1' 0 (Metric.mem_ball_self hr') c hcV').2.2
    rw [hx2] at h
    exact h
  have hk0 : kfun 0 = 0 := by
    show φ (((F.geom.norm b).ν (εD.symm (γQ 0))).val) = 0
    rw [hγQ0, ← hεu₀, Diffeomorph.symm_apply_apply, hu₀]
    have h := (h1 0 (Metric.mem_ball_self hr) b hbV).2.2
    rw [hx1] at h
    exact h
  -- open sets where the two coordinate changes are defined
  let AF : Set ℂ := DF ∩ (fun z => ((Q.geom.norm c).ν (ε (γF z))).val) ⁻¹' W'
  let AQ : Set ℂ := DQ ∩ (fun w => ((F.geom.norm b).ν (εD.symm (γQ w))).val) ⁻¹' W
  have hαQεγ_cont : ContinuousOn (fun z => ((Q.geom.norm c).ν (ε (γF z))).val) DF :=
    (Q.holNorm c).continuous.comp_continuousOn (hε_cmd.continuous.comp_continuousOn hγF_cmd.continuousOn)
  have hAFopen : IsOpen AF := hαQεγ_cont.isOpen_inter_preimage hDFopen hWo'
  have hαFεγ_cont : ContinuousOn (fun w => ((F.geom.norm b).ν (εD.symm (γQ w))).val) DQ :=
    (F.holNorm b).continuous.comp_continuousOn (hεs_cmd.continuous.comp_continuousOn hγQ_cmd.continuousOn)
  have hAQopen : IsOpen AQ := hαFεγ_cont.isOpen_inter_preimage hDQopen hWo
  have hhfun_cd : ContDiffOn ℂ ω hfun AF := by
    have hinner : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun z => ((Q.geom.norm c).ν (ε (γF z))).val) AF :=
      (Q.holNorm c).comp_contMDiffOn
        ((hε_cmd.comp_contMDiffOn hγF_cmd).mono inter_subset_left)
    have hcomp : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω hfun AF :=
      hφ'.comp hinner fun z hz => hz.2
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  have hkfun_cd : ContDiffOn ℂ ω kfun AQ := by
    have hinner : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g n) ω
        (fun w => ((F.geom.norm b).ν (εD.symm (γQ w))).val) AQ :=
      (F.holNorm b).comp_contMDiffOn
        ((hεs_cmd.comp_contMDiffOn hγQ_cmd).mono inter_subset_left)
    have hcomp : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω kfun AQ :=
      hφ.comp hinner fun z hz => hz.2
    exact contMDiffOn_iff_contDiffOn.mp hcomp
  let U₁ : Set ℂ := AF ∩ hfun ⁻¹' (DQ ∩ Metric.ball (0 : ℂ) r')
  have hU₁open : IsOpen U₁ :=
    hhfun_cd.continuousOn.isOpen_inter_preimage hAFopen (hDQopen.inter Metric.isOpen_ball)
  let V₁ : Set ℂ := (AQ ∩ Metric.ball (0 : ℂ) r') ∩ kfun ⁻¹' DF
  have hAQball_sub : (AQ ∩ Metric.ball (0 : ℂ) r') ⊆ AQ := inter_subset_left
  have hV₁open : IsOpen V₁ :=
    (hkfun_cd.continuousOn.mono hAQball_sub).isOpen_inter_preimage
      (hAQopen.inter Metric.isOpen_ball) hDFopen
  have hy0W' : ((Q.geom.norm c).ν (ε (γF 0))).val ∈ W' := by
    rw [hγF0, hεu₀, hu₀', ← hx2]
    exact (h1' 0 (Metric.mem_ball_self hr') c hcV').1
  have h0U₁ : (0 : ℂ) ∈ U₁ := by
    refine ⟨⟨h0DF, hy0W'⟩, ?_⟩
    show hfun 0 ∈ DQ ∩ Metric.ball (0 : ℂ) r'
    rw [hh0]
    exact ⟨h0DQ, Metric.mem_ball_self hr'⟩
  have hy0W : ((F.geom.norm b).ν (εD.symm (γQ 0))).val ∈ W := by
    rw [hγQ0, ← hεu₀, Diffeomorph.symm_apply_apply, hu₀, ← hx1]
    exact (h1 0 (Metric.mem_ball_self hr) b hbV).1
  have hk0DF : kfun 0 ∈ DF := by rw [hk0]; exact h0DF
  have h0V₁ : (0 : ℂ) ∈ V₁ := ⟨⟨⟨h0DQ, hy0W⟩, Metric.mem_ball_self hr'⟩, hk0DF⟩
  -- comparison of the two sides
  have keyF : ∀ z ∈ U₁, hfun z ∈ DQ →
      ((Q.geom.norm c).ν (ε (γF z))).val = ψ' (hfun z) c ∧
      γQ (hfun z) = ε (γF z) := by
    intro z hz hzDQ
    have hy'W : ((Q.geom.norm c).ν (ε (γF z))).val ∈ W' := hz.1.2
    have hφy : φ' (((Q.geom.norm c).ν (ε (γF z))).val) = hfun z := rfl
    have hprojy : Q.F.proj (((Q.geom.norm c).ν (ε (γF z))).val) = c :=
      ((Q.geom.norm c).ν (ε (γF z))).2
    have hinv := (h2' _ hy'W).2
    rw [hφy, hprojy] at hinv
    have hQval : ((Q.geom.norm c).ν (γQ (hfun z))).val = ψ' (hfun z) c :=
      hγQ_val _ hzDQ
    have hQsm := hγQ_sm _ hzDQ
    have hν : (Q.geom.norm c).ν (γQ (hfun z)) = (Q.geom.norm c).ν (ε (γF z)) := by
      apply Subtype.ext
      show ((Q.geom.norm c).ν (γQ (hfun z))).val =
        ((Q.geom.norm c).ν (ε (γF z))).val
      rw [hQval, hinv]
    exact ⟨hinv.symm, (Q.geom.norm c).unique_lift _ _ hQsm hν⟩
  have keyB : ∀ w ∈ V₁,
      ((F.geom.norm b).ν (εD.symm (γQ w))).val = ψ (kfun w) b ∧
      γF (kfun w) = εD.symm (γQ w) := by
    intro w hw
    have hwDF : kfun w ∈ DF := hw.2
    have hyW : ((F.geom.norm b).ν (εD.symm (γQ w))).val ∈ W := hw.1.1.2
    have hφy : φ (((F.geom.norm b).ν (εD.symm (γQ w))).val) = kfun w := rfl
    have hprojy : F.F.proj (((F.geom.norm b).ν (εD.symm (γQ w))).val) = b :=
      ((F.geom.norm b).ν (εD.symm (γQ w))).2
    have hinv := (h2 _ hyW).2
    rw [hφy, hprojy] at hinv
    have hFval := hγF_val (kfun w) hwDF
    have hFsm := hγF_sm (kfun w) hwDF
    have hν : (F.geom.norm b).ν (γF (kfun w)) =
        (F.geom.norm b).ν (εD.symm (γQ w)) := by
      apply Subtype.ext
      show ((F.geom.norm b).ν (γF (kfun w))).val =
        ((F.geom.norm b).ν (εD.symm (γQ w))).val
      rw [hFval, hinv]
    exact ⟨hinv.symm, (F.geom.norm b).unique_lift _ _ hFsm hν⟩
  let S : Set ℂ := U₁ ∩ hfun ⁻¹' V₁
  let T : Set ℂ := V₁ ∩ kfun ⁻¹' U₁
  have hU₁subAF : U₁ ⊆ AF := inter_subset_left
  have hV₁subAQ : V₁ ⊆ AQ := fun w hw => hw.1.1
  have hhfun_cont_U₁ : ContinuousOn hfun U₁ :=
    hhfun_cd.continuousOn.mono hU₁subAF
  have hkfun_cont_V₁ : ContinuousOn kfun V₁ :=
    hkfun_cd.continuousOn.mono hV₁subAQ
  have hSopen : IsOpen S := hhfun_cont_U₁.isOpen_inter_preimage hU₁open hV₁open
  have hTopen : IsOpen T := hkfun_cont_V₁.isOpen_inter_preimage hV₁open hU₁open
  have h0S : (0 : ℂ) ∈ S := by
    refine ⟨h0U₁, ?_⟩
    show hfun 0 ∈ V₁
    rw [hh0]
    exact h0V₁
  have h0T : (0 : ℂ) ∈ T := by
    refine ⟨h0V₁, ?_⟩
    show kfun 0 ∈ U₁
    rw [hk0]
    exact h0U₁
  have hleft : ∀ z ∈ S, kfun (hfun z) = z := by
    intro z hz
    have hzU : z ∈ U₁ := hz.1
    have hzV : hfun z ∈ V₁ := hz.2
    have hzDQ : hfun z ∈ DQ := hzV.1.1.1
    have hkey := keyF z hzU hzDQ
    have hsymm : εD.symm (γQ (hfun z)) = γF z := by
      rw [hkey.2]
      exact Diffeomorph.symm_apply_apply εD (γF z)
    calc kfun (hfun z) = φ (((F.geom.norm b).ν (γF z)).val) := by
          show φ (((F.geom.norm b).ν (εD.symm (γQ (hfun z)))).val) = _
          rw [hsymm]
      _ = φ (ψ z b) := by rw [hγF_val z hzU.1.1]
      _ = z := (h1 z (hDFball hzU.1.1) b hbV).2.2
  have hright : ∀ w ∈ T, hfun (kfun w) = w := by
    intro w hw
    have hwV : w ∈ V₁ := hw.1
    have hkey := keyB w hwV
    have hεeq : εD (γF (kfun w)) = γQ w := by
      rw [hkey.2]
      exact Diffeomorph.apply_symm_apply εD (γQ w)
    calc hfun (kfun w) = φ' (((Q.geom.norm c).ν (γQ w)).val) := by
          show φ' (((Q.geom.norm c).ν (εD (γF (kfun w)))).val) = _
          rw [hεeq]
      _ = φ' (ψ' w c) := by rw [hγQ_val w hwV.1.1.1]
      _ = w := (h1' w hwV.1.2 c hcV').2.2
  have hmatch : ∀ z ∈ S, ∀ y : (F.obj b).val.curve.C,
      (F.realise b y).val = ψ z b → (Q.realise c (e.hom y)).val = ψ' (hfun z) c := by
    intro z hz y hy
    have hzU : z ∈ U₁ := hz.1
    have hzDF : z ∈ DF := hzU.1.1
    have hzDQ : hfun z ∈ DQ := hz.2.1.1.1
    have hkey := keyF z hzU hzDQ
    have h1' : (F.obj b).val.curve.ν ((F.norm b).symm (γF z)) = y := by
      apply (F.realise b).injective
      apply Subtype.ext
      show (F.realise b ((F.obj b).val.curve.ν ((F.norm b).symm (γF z)))).val =
        (F.realise b y).val
      rw [← hαF_pt (γF z), hγF_val z hzDF]
      exact hy.symm
    rw [← h1', ← hε_pt (γF z)]
    exact hkey.1
  have hSball : S ⊆ Metric.ball (0 : ℂ) r := fun z hz => hDFball hz.1.1.1
  have hTball : T ⊆ Metric.ball (0 : ℂ) r' := fun w hw => hw.1.1.2
  have hhfun_cd_S : ContDiffOn ℂ ω hfun S :=
    hhfun_cd.mono (fun z hz => hz.1.1)
  have hkfun_cd_T : ContDiffOn ℂ ω kfun T :=
    hkfun_cd.mono (fun w hw => hw.1.1.1)
  let h : PartialHomeomorph ℂ ℂ :=
    { toFun := hfun
      invFun := kfun
      source := S
      target := T
      map_source' := fun z hz => by
        refine ⟨hz.2, ?_⟩
        show kfun (hfun z) ∈ U₁
        rw [hleft z hz]
        exact hz.1
      map_target' := fun w hw => by
        refine ⟨hw.2, ?_⟩
        show hfun (kfun w) ∈ V₁
        rw [hright w hw]
        exact hw.1
      left_inv' := fun z hz => hleft z hz
      right_inv' := fun w hw => hright w hw
      open_source := hSopen
      open_target := hTopen
      continuousOn_toFun := hhfun_cd_S.continuousOn
      continuousOn_invFun := hkfun_cd_T.continuousOn }
  refine ⟨h, h0S, hh0, hSball, hTball, hhfun_cd_S, hkfun_cd_T, ?_⟩
  intro z hz
  exact hmatch z hz

end ImplicitAtlas.Impl.Full.XP.TerminalAnalysis.RecoveredCurveFamilies.Charts.Node.Universality.Existence

end
