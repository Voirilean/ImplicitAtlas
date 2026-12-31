import ImplicitAtlas.Specs.Full.HF.TrajDMUniqueContSplit
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal.Beltrami
import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal.Submersion
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Local isothermal holomorphic disc charts on smooth fibres (`IsothermalFibreChartsStep`)

Combines:
1. `exists_smoothFibreTrivialization` (`Submersion.lean`): a local `C^3` submersion
   trivialization `Ψ` with inverse `(eB ∘ proj, π₂)` and `C^2` pullback Beltrami
   coefficient `μ` vanishing at `(y₀, 0)`;
2. `solve_beltrami_family` (`Beltrami.lean`): a continuous family of `C^1` Beltrami
   homeomorphisms `F y : ℂ → ℂ` with inverses `H y` satisfying `∂_z̄ (F y) = μ(y, δ·) ∂_z (F y)`
   on `ball 0 1`;

to construct `IsothermalFibreChart P b₀ p₀` at every smooth point `p₀` of a genus-0
`DM.CurvePatch 0 n`, thereby proving `IsothermalFibreChartsStep`.
-/

noncomputable section

open Set Metric Complex Filter Topology
open scoped Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.HF.TrajDMUniqueContSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal

/-- If `g : ℂ → ℂ` is real-differentiable at `z` and its real derivative commutes with
multiplication by `I`, then `g` is complex-differentiable at `z` with derivative
`fderiv ℝ g z 1`. -/
private lemma hasDerivAt_of_fderiv_comm_I {g : ℂ → ℂ} {z : ℂ}
    (hd : DifferentiableAt ℝ g z)
    (hI : ∀ v : ℂ, fderiv ℝ g z (Complex.I * v) = Complex.I * fderiv ℝ g z v) :
    HasDerivAt g (fderiv ℝ g z 1) z := by
  rw [hasDerivAt_iff_isLittleO]
  have hR := hd.hasFDerivAt.isLittleO
  refine hR.congr (fun y => ?_) (fun _ => rfl)
  congr 1
  have hlin : ∀ v : ℂ, fderiv ℝ g z v = v * fderiv ℝ g z 1 := by
    intro v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by
      simp only [Complex.real_smul, mul_one, Complex.re_add_im]
    conv_lhs => rw [hv]
    rw [map_add, map_smul, map_smul]
    have hI1 : fderiv ℝ g z Complex.I = Complex.I * fderiv ℝ g z 1 := by
      simpa only [mul_one] using hI 1
    rw [hI1]
    simp only [Complex.real_smul]
    conv_rhs => rw [← Complex.re_add_im v]
    ring
  rw [hlin (y - z), smul_eq_mul]

/-- Congruence of `P.geom.j` across equal basepoints in `P.T`. -/
private lemma j_val_eq_of_eq {n : ℕ} (P : DM.CurvePatch 0 n)
    {p q : P.T} (hpq : p = q)
    (hp : p ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    (hq : q ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n))
    (v : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) p)
    (w : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) q)
    (hvw : (v.val : DM.TotalModel 0 n) = (w.val : DM.TotalModel 0 n)) :
    ((P.geom.j p hp v).val : DM.TotalModel 0 n) = ((P.geom.j q hq w).val : DM.TotalModel 0 n) := by
  subst hpq
  have hv : v = w := Subtype.ext hvw
  rw [hv]

/-- On a smooth fibre point `p = T.Ψ y z ∈ T.W₀`, the vertical differential of `T.π₂` is
injective on `P.F.vertical`. -/
private lemma vertical_π₂_injective {n : ℕ} (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) (T : SmoothFibreTrivialization P b₀ p₀)
    (y : DM.BaseModel 0 n) (hy : y ∈ Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) T.ρB)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) T.ρZ)
    (v : P.F.vertical 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) (T.Ψ y z))
    (hv0 : mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) T.π₂ (T.Ψ y z) v.val = 0) :
    v.val = 0 := by
  letI := P.geom.base
  letI := P.geom.total
  let p := T.Ψ y z
  let eB := chartAt (DM.BaseModel 0 n) b₀
  let eT := chartAt (DM.TotalModel 0 n) p
  let q₀ := eT p
  have hpW₀ : p ∈ T.W₀ := T.Ψ_mem_W₀ y hy z hz
  have hproj_src : P.F.proj p ∈ eB.source := T.W₀_proj_source p hpW₀
  have hproj_y : eB (P.F.proj p) = y := T.proj_Ψ y hy z hz
  have hπ₂_z : T.π₂ p = z := T.π₂_Ψ y hy z hz
  have hp_src : p ∈ eT.source := mem_chart_source (DM.TotalModel 0 n) p
  have hq₀_tgt : q₀ ∈ eT.target := mem_chart_target (DM.TotalModel 0 n) p
  have heT_q₀ : eT.symm q₀ = p := eT.left_inv hp_src
  let f : DM.BaseModel 0 n × ℂ → DM.TotalModel 0 n := fun r => eT (T.Ψ r.1 r.2)
  let g₁ : DM.TotalModel 0 n → DM.BaseModel 0 n := fun u => eB (P.F.proj (eT.symm u))
  let g₂ : DM.TotalModel 0 n → ℂ := fun u => T.π₂ (eT.symm u)
  have hfg_id : (f ∘ fun u => (g₁ u, g₂ u)) =ᶠ[𝓝 q₀] id := by
    have hU : IsOpen (eT.target ∩ eT.symm ⁻¹' T.W₀) :=
      eT.continuousOn_symm.isOpen_inter_preimage eT.open_target T.isOpen_W₀
    have hq₀U : q₀ ∈ eT.target ∩ eT.symm ⁻¹' T.W₀ := ⟨hq₀_tgt, by simpa [heT_q₀] using hpW₀⟩
    filter_upwards [hU.mem_nhds hq₀U] with u hu
    simp only [Function.comp_apply, id_eq, f, g₁, g₂]
    rw [(T.W₀_mapsTo (eT.symm u) hu.2).2.2, eT.right_inv hu.1]
  have hf : DifferentiableAt ℝ f (y, z) := by
    have hnhds : Metric.ball (chartAt (DM.BaseModel 0 n) b₀ b₀) T.ρB ×ˢ Metric.ball (0 : ℂ) T.ρZ ∈
        𝓝 (y, z) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod (Metric.isOpen_ball.mem_nhds hy) (Metric.isOpen_ball.mem_nhds hz)
    have hΨ_m : MDifferentiableAt 𝓘(ℝ, DM.BaseModel 0 n × ℂ) 𝓘(ℝ, DM.TotalModel 0 n)
        (fun r : DM.BaseModel 0 n × ℂ => T.Ψ r.1 r.2) (y, z) :=
      (T.Ψ_contMDiff.contMDiffAt hnhds).mdifferentiableAt (by norm_num)
    have h := hΨ_m.2
    simpa only [DifferentiableWithinAtProp, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq,
      Set.range_id, Set.preimage_univ, Set.inter_univ, differentiableWithinAt_univ] using h
  have h1_m : MDifferentiableAt 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n)
      (eB ∘ P.F.proj) p :=
    (((contMDiffOn_chart (n := ∞)).contMDiffAt (eB.open_source.mem_nhds hproj_src)).comp p
      P.geom.projection.contMDiffAt).mdifferentiableAt (by simp)
  have h2_m : MDifferentiableAt 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) T.π₂ p :=
    (T.π₂_contMDiff.contMDiffAt (T.isOpen_W₀.mem_nhds hpW₀)).mdifferentiableAt (by simp)
  have hg₁ : DifferentiableAt ℝ g₁ q₀ := by
    have h := h1_m.2
    simpa only [DifferentiableWithinAtProp, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq,
      Set.range_id, Set.preimage_univ, Set.inter_univ, differentiableWithinAt_univ] using h
  have hg₂ : DifferentiableAt ℝ g₂ q₀ := by
    have h := h2_m.2
    simpa only [DifferentiableWithinAtProp, modelWithCornersSelf_coe,
      modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq,
      Set.range_id, Set.preimage_univ, Set.inter_univ, differentiableWithinAt_univ] using h
  have hgq₀ : (g₁ q₀, g₂ q₀) = (y, z) := Prod.ext (by simp [g₁, heT_q₀, hproj_y]) (by simp [g₂, heT_q₀, hπ₂_z])
  have hchain : fderiv ℝ (f ∘ fun u => (g₁ u, g₂ u)) q₀ =
      (fderiv ℝ f (y, z)).comp ((fderiv ℝ g₁ q₀).prod (fderiv ℝ g₂ q₀)) := by
    have hf' : HasFDerivAt f (fderiv ℝ f (y, z)) (g₁ q₀, g₂ q₀) := by
      rw [hgq₀]; exact hf.hasFDerivAt
    exact (hf'.comp q₀ (hg₁.hasFDerivAt.prod hg₂.hasFDerivAt)).fderiv
  have hid : fderiv ℝ (f ∘ fun u => (g₁ u, g₂ u)) q₀ = ContinuousLinearMap.id ℝ (DM.TotalModel 0 n) := by
    rw [hfg_id.fderiv_eq, fderiv_id]
  have h1 := congrArg (fun (L : DM.TotalModel 0 n →L[ℝ] DM.TotalModel 0 n) => L v.val) (hid.symm.trans hchain)
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply] at h1
  have hg₁_v : fderiv ℝ g₁ q₀ v.val = 0 := by
    have hmf : (mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) (eB ∘ P.F.proj) p :
        DM.TotalModel 0 n →L[ℝ] DM.BaseModel 0 n) = fderiv ℝ g₁ q₀ := by
      rw [mfderiv, if_pos h1_m]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, id_eq, Set.range_id,
        fderivWithin_univ]
      rfl
    rw [← hmf]
    have heB_m : MDifferentiableAt 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) eB (P.F.proj p) :=
      ((contMDiffOn_chart (n := ∞)).contMDiffAt (eB.open_source.mem_nhds hproj_src)).mdifferentiableAt
        (by simp)
    have hc := mfderiv_comp p heB_m (P.geom.projection.contMDiffAt.mdifferentiableAt (by simp))
    have hvp : mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) P.F.proj p v.val = 0 :=
      v.property
    have hc' := congrArg (fun (L : TangentSpace 𝓘(ℝ, DM.TotalModel 0 n) p →L[ℝ] DM.BaseModel 0 n) => L v.val) hc
    change mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) (eB ∘ P.F.proj) p v.val =
      mfderiv 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) eB (P.F.proj p)
        (mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, DM.BaseModel 0 n) P.F.proj p v.val) at hc'
    rw [hvp, map_zero] at hc'
    exact hc'
  have hg₂_v : fderiv ℝ g₂ q₀ v.val = 0 := by
    have hmf : (mfderiv 𝓘(ℝ, DM.TotalModel 0 n) 𝓘(ℝ, ℂ) T.π₂ p :
        DM.TotalModel 0 n →L[ℝ] ℂ) = fderiv ℝ g₂ q₀ := by
      rw [mfderiv, if_pos h2_m]
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
        Function.id_comp, extChartAt_coe, extChartAt_coe_symm, modelWithCornersSelf_coe,
        modelWithCornersSelf_coe_symm, Function.comp_id, id_eq, Set.range_id,
        fderivWithin_univ]
      rfl
    rw [← hmf]
    exact hv0
  rw [hg₁_v, hg₂_v] at h1
  simpa only [Prod.mk_zero_zero, map_zero] using h1

set_option maxHeartbeats 800000 in
/-- Construction of an `IsothermalFibreChart P b₀ p₀` at any smooth point `p₀` of a
genus-0 `DM.CurvePatch 0 n`. -/
theorem exists_isothermalFibreChart {n : ℕ} (hn : 3 ≤ n) (P : DM.CurvePatch 0 n)
    (b₀ : P.B) (p₀ : P.T) (hproj₀ : P.F.proj p₀ = b₀)
    (hsmooth₀ : p₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n)) :
    Nonempty (IsothermalFibreChart P b₀ p₀) := by
  letI := P.geom.base
  letI := P.geom.total
  letI := P.geom.base_finite
  letI := P.geom.total_finite
  let EB := DM.BaseModel 0 n
  let ET := DM.TotalModel 0 n
  let eB := chartAt EB b₀
  let y₀ : EB := eB b₀
  -- Step 1: Local smooth submersion trivialization and pullback Beltrami coefficient
  obtain ⟨T⟩ := exists_smoothFibreTrivialization P b₀ p₀ hproj₀ hsmooth₀
  -- Step 2: Solve the Beltrami family for `T.μ`
  obtain ⟨rB, δ, hrB_pos, hrB_le, hδ_pos, h2δ_lt, F, H,
    hF_cont, hH_cont, hFH0, hHF, hFH, hH_ball, hF_c1, hFH_deriv, hBeltrami⟩ :=
    solve_beltrami_family T.hρB T.hρZ T.μ_contDiffOn T.μ_center
  have hδ_lt : δ < T.ρZ := by linarith
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ_pos.ne'
  -- Step 3: Base neighborhood `U`, radius `r = 1/2`, map `Φ`
  let U : Set P.B := eB.source ∩ eB ⁻¹' Metric.ball y₀ rB
  have hU_open : IsOpen U := eB.continuousOn.isOpen_inter_preimage eB.open_source isOpen_ball
  have hb₀_U : b₀ ∈ U := ⟨mem_chart_source EB b₀, mem_ball_self hrB_pos⟩
  let r : ℝ := 1 / 2
  have hr_pos : 0 < r := by norm_num
  let Φ : P.B → ℂ → P.T := fun b w => T.Ψ (eB b) ((δ : ℂ) * H (eB b) w)
  have hδH_ball : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r,
      (δ : ℂ) * H (eB b) w ∈ Metric.ball (0 : ℂ) T.ρZ := by
    intro b hb w hw
    have hH1 : H (eB b) w ∈ Metric.ball (0 : ℂ) 1 := hH_ball (eB b) hb.2 w hw
    rw [mem_ball, dist_zero_right] at hH1 ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    calc δ * ‖H (eB b) w‖ < δ * 1 := mul_lt_mul_of_pos_left hH1 hδ_pos
      _ = δ := mul_one δ
      _ < T.ρZ := hδ_lt
  have hΦ_W₀ : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r, Φ b w ∈ T.W₀ := fun b hb w hw =>
    T.Ψ_mem_W₀ (eB b) (ball_subset_ball hrB_le hb.2) _ (hδH_ball b hb w hw)
  have hΦ_smooth : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r,
      Φ b w ∈ P.F.smoothLocus 𝓘(ℝ, EB) 𝓘(ℝ, ET) := fun b hb w hw =>
    T.W₀_smooth (hΦ_W₀ b hb w hw)
  have hΦ_proj : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r, P.F.proj (Φ b w) = b := by
    intro b hb w hw
    have hsrc : P.F.proj (Φ b w) ∈ eB.source := T.W₀_proj_source _ (hΦ_W₀ b hb w hw)
    have heq : eB (P.F.proj (Φ b w)) = eB b :=
      T.proj_Ψ (eB b) (ball_subset_ball hrB_le hb.2) _ (hδH_ball b hb w hw)
    exact eB.injOn hsrc hb.1 heq
  have hΦ_center : Φ b₀ 0 = p₀ := by
    change T.Ψ y₀ ((δ : ℂ) * H y₀ 0) = p₀
    rw [(hFH0 y₀ (mem_ball_self hrB_pos)).2, mul_zero]
    exact T.Ψ_center
  have hΦ_cont : ContinuousOn (fun q : P.B × ℂ => Φ q.1 q.2) (U ×ˢ Metric.ball 0 r) := by
    have heB_cont : ContinuousOn (fun q : P.B × ℂ => eB q.1) (U ×ˢ Metric.ball 0 r) :=
      (eB.continuousOn.mono inter_subset_left).comp continuous_fst.continuousOn (fun _ h => h.1)
    have hH_comp : ContinuousOn (fun q : P.B × ℂ => H (eB q.1) q.2) (U ×ˢ Metric.ball 0 r) := by
      have hpair : ContinuousOn (fun q : P.B × ℂ => (eB q.1, q.2)) (U ×ˢ Metric.ball 0 r) :=
        heB_cont.prod continuous_snd.continuousOn
      exact hH_cont.comp hpair (fun q hq => ⟨hq.1.2, mem_univ _⟩)
    have hpair2 : ContinuousOn (fun q : P.B × ℂ => (eB q.1, (δ : ℂ) * H (eB q.1) q.2))
        (U ×ˢ Metric.ball 0 r) :=
      heB_cont.prod (continuousOn_const.mul hH_comp)
    exact T.Ψ_contMDiff.continuousOn.comp hpair2 (fun q hq =>
      ⟨ball_subset_ball hrB_le hq.1.2, hδH_ball q.1 hq.1 q.2 hq.2⟩)
  -- Step 4: Local fibre coordinate `coord` and open neighborhood `W`
  let coord : P.T → ℂ := fun z => F (eB (P.F.proj z)) ((δ : ℂ)⁻¹ * T.π₂ z)
  let W_pre : Set P.T := T.W₀ ∩ P.F.proj ⁻¹' U
  have hW_pre_open : IsOpen W_pre :=
    T.isOpen_W₀.inter (hU_open.preimage P.F.proj_continuous)
  have hcoord_cont_pre : ContinuousOn coord W_pre := by
    have heB_p : ContinuousOn (fun z : P.T => eB (P.F.proj z)) W_pre :=
      eB.continuousOn.comp P.F.proj_continuous.continuousOn (fun z hz => hz.2.1)
    have hπ₂_p : ContinuousOn (fun z : P.T => (δ : ℂ)⁻¹ * T.π₂ z) W_pre :=
      continuousOn_const.mul (T.π₂_contMDiff.continuousOn.mono inter_subset_left)
    exact hF_cont.comp (heB_p.prod hπ₂_p) (fun z hz => ⟨hz.2.2, mem_univ _⟩)
  let W : Set P.T := W_pre ∩ coord ⁻¹' Metric.ball 0 r
  have hW_open : IsOpen W := hcoord_cont_pre.isOpen_inter_preimage hW_pre_open isOpen_ball
  have hcoord_cont : ContinuousOn coord W := hcoord_cont_pre.mono inter_subset_left
  have hπ₂_p₀ : T.π₂ p₀ = 0 := by
    have h := T.π₂_Ψ y₀ (mem_ball_self T.hρB) 0 (mem_ball_self T.hρZ)
    rwa [T.Ψ_center] at h
  have hcoord_center : coord p₀ = 0 := by
    simp only [coord, hproj₀, hπ₂_p₀, mul_zero]
    exact (hFH0 y₀ (mem_ball_self hrB_pos)).1
  have hp₀_W : p₀ ∈ W := by
    refine ⟨⟨T.mem_W₀, ?_⟩, ?_⟩
    · simp only [mem_preimage, hproj₀]; exact hb₀_U
    · simp only [mem_preimage, hcoord_center]; exact mem_ball_self hr_pos
  have hmapsTo_W : ∀ z ∈ W,
      P.F.proj z ∈ U ∧ coord z ∈ Metric.ball (0 : ℂ) r ∧ Φ (P.F.proj z) (coord z) = z := by
    intro z hz
    refine ⟨hz.1.2, hz.2, ?_⟩
    dsimp only [Φ, coord]
    rw [hHF (eB (P.F.proj z)) hz.1.2.2 ((δ : ℂ)⁻¹ * T.π₂ z), mul_inv_cancel_left₀ hδ_ne]
    exact (T.W₀_mapsTo z hz.1.1).2.2
  -- Step 5: Normalization lift `lift_geom` and `lift`
  let lift_geom : ∀ b : P.B, ℂ → (P.geom.norm b).surface.carrier := fun b w =>
    if h : b ∈ U ∧ w ∈ Metric.ball (0 : ℂ) r then
      Classical.choose ((P.geom.norm b).onto ⟨Φ b w, hΦ_proj b h.1 w h.2⟩)
    else
      Classical.choose ((P.geom.norm b).onto
        ⟨P.F.mark ⟨0, by omega⟩ b, P.F.mark_section ⟨0, by omega⟩ b⟩)
  have hlift_geom_eq : ∀ b (hb : b ∈ U), ∀ w (hw : w ∈ Metric.ball (0 : ℂ) r),
      (P.geom.norm b).ν (lift_geom b w) = ⟨Φ b w, hΦ_proj b hb w hw⟩ := by
    intro b hb w hw
    simp only [lift_geom, dif_pos (And.intro hb hw)]
    exact Classical.choose_spec ((P.geom.norm b).onto ⟨Φ b w, hΦ_proj b hb w hw⟩)
  let lift : ∀ b : P.B, ℂ → (P.obj b).val.curve.N := fun b w =>
    (P.norm b).symm (lift_geom b w)
  have hlift_eq : ∀ b ∈ U, ∀ w ∈ Metric.ball (0 : ℂ) r,
      (P.realise b ((P.obj b).val.curve.ν (lift b w))).val = Φ b w := by
    intro b hb w hw
    rw [P.descent b (lift b w)]
    have hinv : (P.norm b) ((P.norm b).symm (lift_geom b w)) = lift_geom b w :=
      (P.norm b).apply_symm_apply (lift_geom b w)
    dsimp only [lift]
    rw [hinv]
    exact congrArg Subtype.val (hlift_geom_eq b hb w hw)
  have hlift_inj : ∀ b ∈ U, Set.InjOn (lift b) (Metric.ball 0 r) := by
    intro b hb w₁ hw₁ w₂ hw₂ heq
    have hΦeq : Φ b w₁ = Φ b w₂ := by
      rw [← hlift_eq b hb w₁ hw₁, ← hlift_eq b hb w₂ hw₂, heq]
    have hπeq := congrArg T.π₂ hΦeq
    dsimp only [Φ] at hπeq
    rw [T.π₂_Ψ (eB b) (ball_subset_ball hrB_le hb.2) _ (hδH_ball b hb w₁ hw₁),
        T.π₂_Ψ (eB b) (ball_subset_ball hrB_le hb.2) _ (hδH_ball b hb w₂ hw₂)] at hπeq
    have hHeq : H (eB b) w₁ = H (eB b) w₂ := mul_left_cancel₀ hδ_ne hπeq
    have hFeq := congrArg (F (eB b)) hHeq
    rwa [hFH (eB b) hb.2 w₁, hFH (eB b) hb.2 w₂] at hFeq
  -- Step 6: Holomorphicity of `lift b` on `Metric.ball 0 r` for each `b ∈ U`
  have hlift_hol : ∀ b ∈ U, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lift b) (Metric.ball 0 r) := by
    intro b hb
    suffices hgeom : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (lift_geom b) (Metric.ball 0 r) by
      exact (P.norm b).symm.contMDiff.comp_contMDiffOn hgeom
    intro w₀ hw₀
    refine ContMDiffAt.contMDiffWithinAt ?_
    let N := P.geom.norm b
    let x₀ : N.surface.carrier := lift_geom b w₀
    let eS := chartAt ℂ x₀
    let c₀ : ℂ := eS x₀
    let y : EB := eB b
    have hy_rB : y ∈ Metric.ball y₀ rB := hb.2
    have hy_ρB : y ∈ Metric.ball y₀ T.ρB := ball_subset_ball hrB_le hy_rB
    let α : ℂ → ℂ := fun ζ => T.π₂ ((N.ν (eS.symm ζ)).val)
    let β : ℂ → ℂ := fun ζ => F y ((δ : ℂ)⁻¹ * α ζ)
    let Ω_S : Set ℂ := eS.target ∩ (fun ζ => (N.ν (eS.symm ζ)).val) ⁻¹' T.W₀
    have hν_eS_cont : ContinuousOn (fun ζ => (N.ν (eS.symm ζ)).val) eS.target :=
      continuous_subtype_val.continuousOn.comp
        (N.continuous.continuousOn.comp eS.continuousOn_symm (fun _ _ => mem_univ _))
        (fun _ _ => mem_univ _)
    have hΩ_S_open : IsOpen Ω_S :=
      hν_eS_cont.isOpen_inter_preimage eS.open_target T.isOpen_W₀
    have hx₀_src : x₀ ∈ eS.source := mem_chart_source ℂ x₀
    have hc₀_tgt : c₀ ∈ eS.target := eS.map_source hx₀_src
    have heS_c₀ : eS.symm c₀ = x₀ := eS.left_inv hx₀_src
    have hν_x₀ : (N.ν x₀).val = Φ b w₀ := congrArg Subtype.val (hlift_geom_eq b hb w₀ hw₀)
    have hc₀_Ω_S : c₀ ∈ Ω_S := by
      refine ⟨hc₀_tgt, ?_⟩
      simp only [mem_preimage, heS_c₀, hν_x₀]
      exact hΦ_W₀ b hb w₀ hw₀
    have hα_smooth : ContDiffOn ℝ ∞ α Ω_S := by
      have heS_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ eS.symm eS.target :=
        contMDiffOn_chart_symm
      have hν_sm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) ∞ (fun ζ => (N.ν (eS.symm ζ)).val) Ω_S :=
        N.smooth.comp_contMDiffOn (heS_sm.mono inter_subset_left)
      have hα_m : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ α Ω_S :=
        T.π₂_contMDiff.comp hν_sm (fun _ h => h.2)
      exact contMDiffOn_iff_contDiffOn.mp hα_m
    have hα_c₀ : α c₀ = (δ : ℂ) * H y w₀ := by
      simp only [α, heS_c₀, hν_x₀, Φ]
      exact T.π₂_Ψ y hy_ρB _ (hδH_ball b hb w₀ hw₀)
    let Ω₁ : Set ℂ := Ω_S ∩ α ⁻¹' Metric.ball (0 : ℂ) δ
    have hΩ₁_open : IsOpen Ω₁ :=
      hα_smooth.continuousOn.isOpen_inter_preimage hΩ_S_open isOpen_ball
    have hc₀_Ω₁ : c₀ ∈ Ω₁ := by
      refine ⟨hc₀_Ω_S, ?_⟩
      simp only [mem_preimage, hα_c₀, mem_ball, dist_zero_right]
      have hH1 : H y w₀ ∈ Metric.ball (0 : ℂ) 1 := hH_ball y hy_rB w₀ hw₀
      rw [mem_ball, dist_zero_right] at hH1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      linarith [mul_lt_mul_of_pos_left hH1 hδ_pos]
    -- On `Ω_S`, `T.Ψ y (α ζ) = (N.ν (eS.symm ζ)).val`
    have hΨ_α : ∀ ζ ∈ Ω_S, α ζ ∈ Metric.ball (0 : ℂ) T.ρZ ∧
        T.Ψ y (α ζ) = (N.ν (eS.symm ζ)).val := by
      intro ζ hζ
      have hpW₀ : (N.ν (eS.symm ζ)).val ∈ T.W₀ := hζ.2
      have hproj_b : P.F.proj (N.ν (eS.symm ζ)).val = b := (N.ν (eS.symm ζ)).property
      have hm := T.W₀_mapsTo _ hpW₀
      rw [hproj_b] at hm
      exact ⟨hm.2.1, hm.2.2⟩
    -- On `Ω_S`, `fderiv ℝ α ζ (I * v) = T.J (y, α ζ) (fderiv ℝ α ζ v)`
    have hα_J : ∀ ζ ∈ Ω_S, ∀ v : ℂ,
        fderiv ℝ α ζ (Complex.I * v) = T.J (y, α ζ) (fderiv ℝ α ζ v) := by
      intro ζ hζ v
      let x := eS.symm ζ
      have hpW₀ : (N.ν x).val ∈ T.W₀ := hζ.2
      have hα_ball : α ζ ∈ Metric.ball (0 : ℂ) T.ρZ := (hΨ_α ζ hζ).1
      have hΨ_eq : T.Ψ y (α ζ) = (N.ν x).val := (hΨ_α ζ hζ).2
      -- Real mfderiv of `eS.symm` at `ζ` commutes with `I * ·` (since `N.surface` is complex)
      have heS_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ :=
        ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
          (eS.open_target.mem_nhds hζ.1)).mdifferentiableAt (by simp)
      have heS_hol : MDifferentiableAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ :=
        ((contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ)) (n := ω)).contMDiffAt
          (eS.open_target.mem_nhds hζ.1)).mdifferentiableAt (by simp)
      have heS_comm_I :
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ (Complex.I * v) =
          N.surface.j x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ v) := by
        have hcd : DifferentiableAt ℂ (chartAt ℂ x ∘ (eS.symm : ℂ → N.surface.carrier)) ζ := by
          have h1 := heS_hol.2
          simpa only [DifferentiableWithinAtProp, modelWithCornersSelf_coe,
            modelWithCornersSelf_coe_symm, Function.id_comp, Function.comp_id, id_eq,
            Set.range_id, Set.preimage_univ, Set.inter_univ, differentiableWithinAt_univ] using h1
        have hfR : fderiv ℝ (chartAt ℂ x ∘ (eS.symm : ℂ → N.surface.carrier)) ζ =
            (fderiv ℂ (chartAt ℂ x ∘ (eS.symm : ℂ → N.surface.carrier)) ζ).restrictScalars ℝ :=
          (hcd.hasFDerivAt.restrictScalars ℝ).fderiv
        let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ
        have hmf : L = fderiv ℝ (chartAt ℂ x ∘ (eS.symm : ℂ → N.surface.carrier)) ζ := by
          change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ = _
          rw [mfderiv, if_pos heS_m]
          simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
            PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
            extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
            Set.range_id, id_eq, fderivWithin_univ]
          rfl
        change L (Complex.I * v) = Complex.I * L v
        rw [hmf, hfR]
        simpa only [smul_eq_mul] using
          map_smul (fderiv ℂ (chartAt ℂ x ∘ (eS.symm : ℂ → N.surface.carrier)) ζ) Complex.I v
      -- Chain rule for `α = T.π₂ ∘ (fun q => (N.ν q).val) ∘ eS.symm`
      have hν_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) x :=
        N.smooth.contMDiffAt.mdifferentiableAt (by simp)
      have hπ₂_m : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val :=
        (T.π₂_contMDiff.contMDiffAt (T.isOpen_W₀.mem_nhds hpW₀)).mdifferentiableAt (by simp)
      have hα_deriv : ∀ u : ℂ, fderiv ℝ α ζ u =
          mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) x
              (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ u)) := by
        intro u
        have hc1 := mfderiv_comp ζ (hπ₂_m.comp x hν_m) heS_m
        have hc2 := mfderiv_comp x hπ₂_m hν_m
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α ζ =
            (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val).comp
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) x).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ)) := by
          refine hc1.trans ?_
          change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (T.π₂ ∘ fun q => (N.ν q).val) x).comp _ = _
          rw [hc2, ContinuousLinearMap.comp_assoc]
          rfl
        rw [← mfderiv_eq_fderiv, h1]
        rfl
      rw [hα_deriv (Complex.I * v), hα_deriv v]
      let w : TangentSpace 𝓘(ℝ, ℂ) x :=
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) ζ v
      rw [heS_comm_I]
      have hcompat := P.geom.compatible b x (T.W₀_smooth hpW₀) w
      have hcomp_val : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) x (N.surface.j x w) =
          (P.geom.j (N.ν x).val (T.W₀_smooth hpW₀) (N.dν x w)).val :=
        (congrArg Subtype.val hcompat).symm
      rw [hcomp_val]
      -- Transport `T.J_vertical` along `hΨ_eq : T.Ψ y (α ζ) = (N.ν x).val`
      have hJv : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val
            ((P.geom.j (N.ν x).val (T.W₀_smooth hpW₀) (N.dν x w)).val) =
          T.J (y, α ζ) (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val (N.dν x w).val) := by
        have hv_Ψ : (N.dν x w).val ∈ P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (T.Ψ y (α ζ)) := by
          rw [hΨ_eq]; exact (N.dν x w).property
        have hJ0 := T.J_vertical y hy_ρB (α ζ) hα_ball ⟨(N.dν x w).val, hv_Ψ⟩
        have hjeq := j_val_eq_of_eq P hΨ_eq
          (T.W₀_smooth (T.Ψ_mem_W₀ y hy_ρB (α ζ) hα_ball)) (T.W₀_smooth hpW₀)
          ⟨(N.dν x w).val, hv_Ψ⟩ (N.dν x w) rfl
        have hmf_eq : ∀ u : ET,
            mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (T.Ψ y (α ζ)) u =
            mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν x).val u := by
          intro u; rw [hΨ_eq]
        rw [← hmf_eq, ← hjeq, hJ0, hmf_eq]
      exact hJv
    -- On `Ω₁`, `β` is `ℝ`-differentiable and `fderiv ℝ β ζ (I * v) = I * fderiv ℝ β ζ v`
    have hβ_hol : DifferentiableOn ℂ β Ω₁ := by
      intro ζ hζ
      have hζS : ζ ∈ Ω_S := hζ.1
      have hα_ballδ : α ζ ∈ Metric.ball (0 : ℂ) δ := hζ.2
      have hα_ballρ : α ζ ∈ Metric.ball (0 : ℂ) T.ρZ := (hΨ_α ζ hζS).1
      let u : ℂ := (δ : ℂ)⁻¹ * α ζ
      have hu_ball : u ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball, dist_zero_right] at hα_ballδ ⊢
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
        calc δ⁻¹ * ‖α ζ‖ < δ⁻¹ * δ := mul_lt_mul_of_pos_left hα_ballδ (inv_pos.mpr hδ_pos)
          _ = 1 := inv_mul_cancel₀ hδ_pos.ne'
      have hα_d : DifferentiableAt ℝ α ζ :=
        (hα_smooth.contDiffAt (hΩ_S_open.mem_nhds hζS)).differentiableAt (by simp)
      have hsc_d : DifferentiableAt ℝ (fun z => (δ : ℂ)⁻¹ * α z) ζ :=
        (differentiableAt_const _).mul hα_d
      have hFy_d : DifferentiableAt ℝ (F y) u :=
        (hF_c1 y hy_rB).differentiable le_rfl u
      have hβ_d : DifferentiableAt ℝ β ζ := hFy_d.comp ζ hsc_d
      have hβ_fderiv : ∀ v : ℂ, fderiv ℝ β ζ v =
          fderiv ℝ (F y) u ((δ : ℂ)⁻¹ * fderiv ℝ α ζ v) := by
        intro v
        have h1 : HasFDerivAt (fun z => (δ : ℂ)⁻¹ * α z)
            ((δ⁻¹ : ℝ) • fderiv ℝ α ζ) ζ := by
          have := hα_d.hasFDerivAt.const_smul (δ⁻¹ : ℝ)
          convert this using 1
          ext z; simp [Complex.real_smul]
        have h2 : HasFDerivAt β ((fderiv ℝ (F y) u).comp ((δ⁻¹ : ℝ) • fderiv ℝ α ζ)) ζ :=
          hFy_d.hasFDerivAt.comp ζ h1
        rw [h2.fderiv]
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
          Complex.real_smul, Complex.ofReal_inv]
      have hFy_J : ∀ w : ℂ,
          fderiv ℝ (F y) u (T.J (y, α ζ) w) = Complex.I * fderiv ℝ (F y) u w := by
        have hbel := hBeltrami y hy_rB u hu_ball
        have hδu : (δ : ℂ) * u = α ζ := mul_inv_cancel_left₀ hδ_ne (α ζ)
        rw [hδu, T.μ_def] at hbel
        exact fderiv_comp_J_of_beltrami hFy_d
          (T.J_sq (y, α ζ) ⟨hy_ρB, hα_ballρ⟩)
          (T.J_im_pos (y, α ζ) ⟨hy_ρB, hα_ballρ⟩).ne'
          (T.J_den_ne (y, α ζ) ⟨hy_ρB, hα_ballρ⟩) hbel
      have hβ_comm_I : ∀ v : ℂ,
          fderiv ℝ β ζ (Complex.I * v) = Complex.I * fderiv ℝ β ζ v := by
        intro v
        rw [hβ_fderiv (Complex.I * v), hβ_fderiv v, hα_J ζ hζS v]
        have hsmul : (δ : ℂ)⁻¹ * T.J (y, α ζ) (fderiv ℝ α ζ v) =
            T.J (y, α ζ) ((δ : ℂ)⁻¹ * fderiv ℝ α ζ v) := by
          have h1 : ∀ z : ℂ, (δ : ℂ)⁻¹ * z = (δ⁻¹ : ℝ) • z := fun z => by
            simp [Complex.real_smul]
          rw [h1, h1, map_smul]
        rw [hsmul, hFy_J]
      exact (hasDerivAt_of_fderiv_comm_I hβ_d hβ_comm_I).differentiableAt.differentiableWithinAt
    -- Therefore `β` is `ContDiffAt ℂ ω β c₀`
    have hβ_an : AnalyticOnNhd ℂ β Ω₁ := hβ_hol.analyticOnNhd hΩ₁_open
    have hβ_cω : ContDiffAt ℂ ω β c₀ := (hβ_an c₀ hc₀_Ω₁).contDiffAt
    -- Show `deriv β c₀ ≠ 0`
    have hβ_deriv_ne : deriv β c₀ ≠ 0 := by
      have hα_d : DifferentiableAt ℝ α c₀ :=
        (hα_smooth.contDiffAt (hΩ_S_open.mem_nhds hc₀_Ω_S)).differentiableAt (by simp)
      have hu₀ : (δ : ℂ)⁻¹ * α c₀ = H y w₀ := by
        rw [hα_c₀, inv_mul_cancel_left₀ hδ_ne]
      obtain ⟨eF, heF, _⟩ := hFH_deriv y hy_rB w₀
      have hβ_dR : HasFDerivAt β (eF.toContinuousLinearMap.comp ((δ⁻¹ : ℝ) • fderiv ℝ α c₀)) c₀ := by
        have h1 : HasFDerivAt (fun z => (δ : ℂ)⁻¹ * α z)
            ((δ⁻¹ : ℝ) • fderiv ℝ α c₀) c₀ := by
          have := hα_d.hasFDerivAt.const_smul (δ⁻¹ : ℝ)
          convert this using 1
          ext z; simp [Complex.real_smul]
        rw [← hu₀] at heF
        exact heF.comp c₀ h1
      have hβ_dℂ : HasDerivAt β (deriv β c₀) c₀ :=
        ((hβ_hol c₀ hc₀_Ω₁).differentiableAt (hΩ₁_open.mem_nhds hc₀_Ω₁)).hasDerivAt
      intro h0
      have h1_zero : fderiv ℝ β c₀ 1 = 0 := by
        have hR := (hβ_dℂ.hasFDerivAt.restrictScalars ℝ).fderiv
        rw [hR]
        simp [h0]
      rw [hβ_dR.fderiv] at h1_zero
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply] at h1_zero
      have h2_zero : (δ⁻¹ : ℝ) • fderiv ℝ α c₀ 1 = 0 := by
        have := congrArg eF.symm h1_zero
        simpa using this
      have h3_zero : fderiv ℝ α c₀ 1 = 0 := by
        rcases smul_eq_zero.mp h2_zero with hinv | h3
        · exact absurd hinv (inv_ne_zero hδ_pos.ne')
        · exact h3
      -- Show `fderiv ℝ α c₀ 1 = 0` contradicts `N.immersion x₀` + `vertical_π₂_injective`
      have hx₀_W₀ : (N.ν x₀).val ∈ T.W₀ := by
        rw [← heS_c₀]; exact hc₀_Ω_S.2
      have heS_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) c₀ :=
        ((contMDiffOn_chart_symm (n := ∞)).contMDiffAt
          (eS.open_target.mem_nhds hc₀_tgt)).mdifferentiableAt (by simp)
      have hν_m : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) (eS.symm c₀) :=
        N.smooth.contMDiffAt.mdifferentiableAt (by simp)
      have hπ₂_m : MDifferentiableAt 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν (eS.symm c₀)).val :=
        (T.π₂_contMDiff.contMDiffAt (T.isOpen_W₀.mem_nhds hc₀_Ω_S.2)).mdifferentiableAt (by simp)
      let e1 : TangentSpace 𝓘(ℝ, ℂ) c₀ := (1 : ℂ)
      let w1 : TangentSpace 𝓘(ℝ, ℂ) (eS.symm c₀) :=
        mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) c₀ e1
      have hα_1 : fderiv ℝ α c₀ (1 : ℂ) =
          mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν (eS.symm c₀)).val
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) (eS.symm c₀) w1) := by
        have hc1 := mfderiv_comp c₀ (hπ₂_m.comp (eS.symm c₀) hν_m) heS_m
        have hc2 := mfderiv_comp (eS.symm c₀) hπ₂_m hν_m
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) α c₀ =
            (mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (N.ν (eS.symm c₀)).val).comp
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ET) (fun q => (N.ν q).val) (eS.symm c₀)).comp
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) c₀)) := by
          refine hc1.trans ?_
          rw [hc2, ContinuousLinearMap.comp_assoc]
        rw [← mfderiv_eq_fderiv, h1]
        rfl
      -- `w1 = (1 : ℂ)` because `eS = chartAt ℂ x₀` and `eS.symm c₀ = x₀`
      have heS_d1 : (w1 : ℂ) = (1 : ℂ) := by
        have hcomp : (eS ∘ (eS.symm : ℂ → N.surface.carrier)) =ᶠ[𝓝 c₀] id := by
          filter_upwards [eS.open_target.mem_nhds hc₀_tgt] with ζ hζ
          exact eS.right_inv hζ
        let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) c₀
        have hmf : L = fderiv ℝ (eS ∘ (eS.symm : ℂ → N.surface.carrier)) c₀ := by
          change mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (eS.symm : ℂ → N.surface.carrier) c₀ = _
          rw [mfderiv, if_pos heS_m]
          simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
            PartialEquiv.refl_symm, PartialEquiv.refl_coe, Function.comp_id,
            extChartAt_coe, modelWithCornersSelf_coe, Function.id_comp,
            Set.range_id, id_eq, fderivWithin_univ, heS_c₀]
          rfl
        change L (1 : ℂ) = (1 : ℂ)
        rw [hmf, hcomp.fderiv_eq, fderiv_id]; rfl
      rw [hα_1] at h3_zero
      have hΨ_c₀ : T.Ψ y (α c₀) = (N.ν (eS.symm c₀)).val := (hΨ_α c₀ hc₀_Ω_S).2
      have hv_Ψ : (N.dν (eS.symm c₀) w1).val ∈
          P.F.vertical 𝓘(ℝ, EB) 𝓘(ℝ, ET) (T.Ψ y (α c₀)) := by
        rw [hΨ_c₀]; exact (N.dν (eS.symm c₀) w1).property
      have hπ₂_0 : mfderiv 𝓘(ℝ, ET) 𝓘(ℝ, ℂ) T.π₂ (T.Ψ y (α c₀))
          (N.dν (eS.symm c₀) w1).val = 0 := by
        rw [hΨ_c₀]; exact h3_zero
      have hdν_0 := vertical_π₂_injective P b₀ p₀ T y hy_ρB (α c₀) (hΨ_α c₀ hc₀_Ω_S).1
        ⟨_, hv_Ψ⟩ hπ₂_0
      have hw_0 : w1 = 0 :=
        N.immersion (eS.symm c₀) (by simpa [ImplicitAtlas.Full.AN.FibreNormalization.dν] using hdν_0)
      have hw_0' : (w1 : ℂ) = 0 := hw_0
      rw [heS_d1] at hw_0'
      exact (one_ne_zero : (1 : ℂ) ≠ 0) hw_0'
    -- Apply complex inverse function theorem to `β` at `c₀`
    let eβ : ℂ ≃L[ℂ] ℂ :=
      ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 (deriv β c₀) hβ_deriv_ne)
    have hβ_fderiv_ℂ : HasFDerivAt β (eβ : ℂ →L[ℂ] ℂ) c₀ := by
      have hd : HasDerivAt β (deriv β c₀) c₀ :=
        ((hβ_hol c₀ hc₀_Ω₁).differentiableAt (hΩ₁_open.mem_nhds hc₀_Ω₁)).hasDerivAt
      have heq : (eβ : ℂ →L[ℂ] ℂ) = ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv β c₀) := by
        refine ContinuousLinearMap.ext fun v => ?_
        simp [eβ, ContinuousLinearEquiv.unitsEquivAut, mul_comm]
      rw [heq]
      exact hd.hasFDerivAt
    have hβ_strict : HasStrictFDerivAt β (eβ : ℂ →L[ℂ] ℂ) c₀ :=
      hβ_cω.hasStrictFDerivAt' hβ_fderiv_ℂ (by simp)
    let φ := hβ_strict.toPartialHomeomorph β
    have hβ_c₀ : β c₀ = w₀ := by
      simp only [β, hα_c₀, inv_mul_cancel_left₀ hδ_ne]
      exact hFH y hy_rB w₀
    have hw₀_φ : w₀ ∈ φ.target := by
      rw [← hβ_c₀]; exact hβ_strict.image_mem_toPartialHomeomorph_target
    have hφ_symm_w₀ : φ.symm w₀ = c₀ := by
      rw [← hβ_c₀]; exact φ.left_inv hβ_strict.mem_toPartialHomeomorph_source
    have hφ_symm_cω : ContDiffAt ℂ ω φ.symm w₀ := by
      have hli := hβ_cω.to_localInverse hβ_fderiv_ℂ (by simp)
      have heq : φ.symm = hβ_strict.localInverse β eβ c₀ := rfl
      rw [heq, ← hβ_c₀]
      exact hli
    -- On an open neighborhood `V₀` of `w₀`, `lift_geom b = eS.symm ∘ φ.symm`
    let V₀ : Set ℂ := φ.target ∩ Metric.ball (0 : ℂ) r ∩ φ.symm ⁻¹' Ω₁
    have hV₀_open : IsOpen V₀ :=
      (φ.continuousOn_symm.mono inter_subset_left).isOpen_inter_preimage
        (φ.open_target.inter isOpen_ball) hΩ₁_open
    have hw₀_V₀ : w₀ ∈ V₀ := ⟨⟨hw₀_φ, hw₀⟩, by simp [hφ_symm_w₀, hc₀_Ω₁]⟩
    have hlift_eq_loc : lift_geom b =ᶠ[𝓝 w₀] (fun w => eS.symm (φ.symm w)) := by
      filter_upwards [hV₀_open.mem_nhds hw₀_V₀] with w hw
      have hζ_Ω₁ : φ.symm w ∈ Ω₁ := hw.2
      have hζ_Ω_S : φ.symm w ∈ Ω_S := hζ_Ω₁.1
      have hβ_ζ : β (φ.symm w) = w := by
        change φ (φ.symm w) = w
        exact φ.right_inv hw.1.1
      have hα_ζ : α (φ.symm w) = (δ : ℂ) * H y w := by
        have h1 : H y (β (φ.symm w)) = (δ : ℂ)⁻¹ * α (φ.symm w) :=
          hHF y hy_rB ((δ : ℂ)⁻¹ * α (φ.symm w))
        rw [hβ_ζ] at h1
        have h2 := congrArg (fun z => (δ : ℂ) * z) h1
        dsimp only at h2
        rw [mul_inv_cancel_left₀ hδ_ne] at h2
        exact h2.symm
      have hν_eq_val : (N.ν (eS.symm (φ.symm w))).val = Φ b w := by
        rw [← (hΨ_α (φ.symm w) hζ_Ω_S).2, hα_ζ]
      have hν_eq : N.ν (eS.symm (φ.symm w)) = N.ν (lift_geom b w) := by
        apply Subtype.ext
        rw [hν_eq_val]
        exact (congrArg Subtype.val (hlift_geom_eq b hb w hw.1.2)).symm
      exact (N.unique_lift (eS.symm (φ.symm w)) (lift_geom b w)
        (by rw [hν_eq_val]; exact hΦ_smooth b hb w hw.1.2) hν_eq).symm
    have hcomp_cω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (fun w => eS.symm (φ.symm w)) w₀ := by
      have heS_cω : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω eS.symm (φ.symm w₀) := by
        rw [hφ_symm_w₀]
        exact (contMDiffOn_chart_symm (I := 𝓘(ℂ, ℂ))).contMDiffAt (eS.open_target.mem_nhds hc₀_tgt)
      exact heS_cω.comp w₀ hφ_symm_cω.contMDiffAt
    exact hcomp_cω.congr_of_eventuallyEq hlift_eq_loc
  exact ⟨{
    U := U
    isOpen_U := hU_open
    mem_U := hb₀_U
    r := r
    hr := hr_pos
    Φ := Φ
    continuousOn_Φ := hΦ_cont
    center := hΦ_center
    proj_eq := hΦ_proj
    smooth_mem := hΦ_smooth
    lift := lift
    lift_eq := hlift_eq
    lift_hol := hlift_hol
    lift_inj := hlift_inj
    W := W
    isOpen_W := hW_open
    mem_W := hp₀_W
    coord := coord
    continuousOn_coord := hcoord_cont
    coord_center := hcoord_center
    mapsTo_W := hmapsTo_W
  }⟩

namespace Basic

/-- Main export fulfilling `XT3_HF_TRAJ_DM_UNIQUE_CONT_ISOTHERMAL`. -/
theorem proved : IsothermalFibreChartsStep :=
  fun _n hn P b₀ p₀ hproj₀ hsmooth₀ =>
    exists_isothermalFibreChart hn P b₀ p₀ hproj₀ hsmooth₀

end Basic

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Isothermal
