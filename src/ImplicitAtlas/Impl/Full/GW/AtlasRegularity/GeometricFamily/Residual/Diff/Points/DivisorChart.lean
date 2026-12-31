import ImplicitAtlas.Specs.Full.GW.AtlasFamilyResidualDiff
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points.ImplicitC2

/-!
# Local Codimension-2 Divisor Chart Around Each Marked Point

For each marked point index `i : Fin I.r` of `(I, g, w)` with `g.Good` and `w.Good`:
1. The basepoint `w.pts 0 0 i` lies in some core disk `g.c.pos 0 idx z₀` with `z₀ ∈ disk 1`.
2. Composing the local codimension-2 chart `(c, π)` of `Dpt i` at `x₀ = g.u 0 (g.c.pos 0 idx z₀)`
   with `g.tube.exp` and `(g.frame idx ·).symm` produces a `p`-independent smooth map
   `Ψ : PlaneCoord × I.R → ℝ × ℝ` on a product ball `ball z₀ ρ₀ ×ˢ ball 0 δ₀` with:
   - `Ψ (z₀, 0) = 0`,
   - `partialX Ψ (z₀, 0) = A` invertible (`PlaneCoord ≃L[ℝ] ℝ × ℝ`),
   - uniform `C²` bounds `‖fderiv ℝ Ψ‖ ≤ M₁`, `‖iteratedFDeriv ℝ 2 Ψ‖ ≤ M₂`,
   - exact divisor-interior equivalence `exp(...) ∈ (Dpt i).interior ↔ Ψ = 0`,
   - and `∀ᶠ p in 𝓝 0`, `∀ z ∈ ball z₀ ρ₀`, `(g.c.pos p idx z).val ∈ g.branch i`.
-/

noncomputable section

open scoped Topology Manifold ContDiff
open Set Metric Filter ContinuousLinearMap
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.AtlasFamily
open ImplicitAtlas.Full.AN ImplicitAtlas.Full.EL

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points

set_option maxHeartbeats 800000

section DivisorChart

/-- Packaged `p`-independent codimension-2 divisor chart data at the `i`-th marked point. -/
structure DivisorChartData {I : Context} (g : G I) (i : Fin I.r) where
  idx : Fin g.c.m
  z₀ : PlaneCoord
  hz₀ : z₀ ∈ disk 1
  ρ₀ : ℝ
  δ₀ : ℝ
  M₁ : ℝ
  M₂ : ℝ
  hρ₀ : 0 < ρ₀
  hδ₀ : 0 < δ₀
  hM₁ : 0 ≤ M₁
  hM₂ : 0 ≤ M₂
  hsub : ball z₀ ρ₀ ⊆ disk 1
  Ψ : PlaneCoord × I.R → ℝ × ℝ
  A : PlaneCoord ≃L[ℝ] ℝ × ℝ
  hΨ₀ : Ψ (z₀, 0) = 0
  hΨ_c2 : ContDiffOn ℝ 2 Ψ (ball z₀ ρ₀ ×ˢ ball (0 : I.R) δ₀)
  hΨ_A : partialX Ψ (z₀, 0) = A.toContinuousLinearMap
  hΨ_d1 : ∀ t ∈ ball z₀ ρ₀ ×ˢ ball (0 : I.R) δ₀, ‖fderiv ℝ Ψ t‖ ≤ M₁
  hΨ_d2 : ∀ t ∈ ball z₀ ρ₀ ×ˢ ball (0 : I.R) δ₀, ‖iteratedFDeriv ℝ 2 Ψ t‖ ≤ M₂
  hΨ_iff : ∀ t ∈ ball z₀ ρ₀ ×ˢ ball (0 : I.R) δ₀,
    g.tube.exp (g.u 0 (g.c.pos 0 idx t.1)) ((g.frame idx t.1).symm t.2) ∈
      (g.D.S.input.Dpt i).interior ↔ Ψ t = 0
  hbranch : ∀ᶠ p in 𝓝 (0 : g.D.P), ∀ z ∈ ball z₀ ρ₀, (g.c.pos p idx z).val ∈ g.branch i

private lemma exists_cle_of_surjective (L : PlaneCoord →L[ℝ] ℝ × ℝ)
    (hsurj : Function.Surjective L) :
    ∃ A : PlaneCoord ≃L[ℝ] ℝ × ℝ, L = A.toContinuousLinearMap := by
  have hfin_eq : Module.finrank ℝ PlaneCoord = Module.finrank ℝ (ℝ × ℝ) := by
    simp [PlaneCoord, finrank_euclideanSpace_fin, Module.finrank_prod]
  have hbij : Function.Bijective L.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mpr hsurj, hsurj⟩
  refine ⟨(LinearEquiv.ofBijective L.toLinearMap hbij).toContinuousLinearEquiv, ?_⟩
  ext v <;> rfl

private lemma divisor_chart_c2_bounds {E R : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup R] [NormedSpace ℝ R] [ProperSpace R]
    (z₀ : E) (hz₀ : z₀ ∈ ball (0 : E) 1)
    (Ψ : E × R → ℝ × ℝ)
    (hΨ_smooth : ContDiffAt ℝ ∞ Ψ (z₀, 0))
    (S_src : Set (E × R)) (hsrc_nhds : S_src ∈ 𝓝 (z₀, (0 : R)))
    (Vz : Set E) (hVz : Vz ∈ 𝓝 z₀) :
    ∃ (ρ₀ δ₀ M₁ M₂ : ℝ),
      0 < ρ₀ ∧ 0 < δ₀ ∧ 0 ≤ M₁ ∧ 0 ≤ M₂ ∧
      ball z₀ ρ₀ ⊆ ball (0 : E) 1 ∧
      ball z₀ ρ₀ ⊆ Vz ∧
      ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀ ⊆ S_src ∧
      ContDiffOn ℝ 2 Ψ (ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀) ∧
      (∀ t ∈ ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀, ‖fderiv ℝ Ψ t‖ ≤ M₁) ∧
      (∀ t ∈ ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀, ‖iteratedFDeriv ℝ 2 Ψ t‖ ≤ M₂) := by
  obtain ⟨U_c2, hU_c2_open, hz_U_c2, hU_c2_raw⟩ :=
    (hΨ_smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn' (m := 2) le_rfl (by simp)
  have hU_c2_nhds : U_c2 ∈ 𝓝 (z₀, (0 : R)) := hU_c2_open.mem_nhds hz_U_c2
  have hU_c2 : ContDiffOn ℝ 2 Ψ U_c2 := by simpa using hU_c2_raw
  have hdisk_nhds : Prod.fst ⁻¹' ball (0 : E) 1 ∈ 𝓝 (z₀, (0 : R)) :=
    continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hz₀)
  have hVz_prod : Prod.fst ⁻¹' Vz ∈ 𝓝 (z₀, (0 : R)) :=
    continuous_fst.continuousAt.preimage_mem_nhds hVz
  have hall_nhds : U_c2 ∩ S_src ∩ (Prod.fst ⁻¹' ball (0 : E) 1) ∩ (Prod.fst ⁻¹' Vz) ∈
      𝓝 (z₀, (0 : R)) :=
    Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hU_c2_nhds hsrc_nhds) hdisk_nhds) hVz_prod
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.mp hall_nhds
  let ρ₀ := r / 2
  let δ₀ := r / 2
  have hρ₀ : 0 < ρ₀ := half_pos hr
  have hδ₀ : 0 < δ₀ := half_pos hr
  have hcb_sub : closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀ ⊆
      U_c2 ∩ S_src ∩ (Prod.fst ⁻¹' ball (0 : E) 1) ∩ (Prod.fst ⁻¹' Vz) := by
    intro t ht
    refine hr_sub ?_
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt ((Metric.mem_closedBall.mp ht.1).trans_lt (half_lt_self hr))
      ((Metric.mem_closedBall.mp ht.2).trans_lt (half_lt_self hr))
  have hbox_sub_U : ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀ ⊆ U_c2 :=
    (Set.prod_mono ball_subset_closedBall ball_subset_closedBall).trans
      (hcb_sub.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_left)))
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ (ball z₀ ρ₀ ×ˢ ball (0 : R) δ₀) :=
    hU_c2.mono hbox_sub_U
  have hK_compact : IsCompact (closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀) :=
    (isCompact_closedBall z₀ ρ₀).prod (isCompact_closedBall (0 : R) δ₀)
  have hK_sub_U : closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀ ⊆ U_c2 :=
    hcb_sub.trans (inter_subset_left.trans (inter_subset_left.trans inter_subset_left))
  have hD1_cont : ContinuousOn (fun t => ‖fderiv ℝ Ψ t‖)
      (closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀) := by
    have hc1 := (hU_c2.continuousOn_fderivWithin hU_c2_open.uniqueDiffOn (by norm_num)).norm.mono hK_sub_U
    refine hc1.congr fun t ht => ?_
    rw [fderivWithin_of_isOpen hU_c2_open (hK_sub_U ht)]
  have hD2_cont : ContinuousOn (fun t => ‖iteratedFDeriv ℝ 2 Ψ t‖)
      (closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀) := by
    have hc2 := (hU_c2.continuousOn_iteratedFDerivWithin (m := 2) le_rfl
      hU_c2_open.uniqueDiffOn).norm.mono hK_sub_U
    refine hc2.congr fun t ht => ?_
    rw [iteratedFDerivWithin_of_isOpen 2 hU_c2_open (hK_sub_U ht)]
  obtain ⟨M₁, hM₁_bd⟩ := hK_compact.exists_bound_of_continuousOn hD1_cont
  obtain ⟨M₂, hM₂_bd⟩ := hK_compact.exists_bound_of_continuousOn hD2_cont
  refine ⟨ρ₀, δ₀, max M₁ 0, max M₂ 0, hρ₀, hδ₀, le_max_right _ _, le_max_right _ _,
    fun z hz => show z ∈ ball (0 : E) 1 from
      (hcb_sub (show (z, (0 : R)) ∈ closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀ from
        ⟨ball_subset_closedBall hz, mem_closedBall_self hδ₀.le⟩)).1.2,
    fun z hz => show z ∈ Vz from
      (hcb_sub (show (z, (0 : R)) ∈ closedBall z₀ ρ₀ ×ˢ closedBall (0 : R) δ₀ from
        ⟨ball_subset_closedBall hz, mem_closedBall_self hδ₀.le⟩)).2,
    fun t ht => (hcb_sub ⟨ball_subset_closedBall ht.1, ball_subset_closedBall ht.2⟩).1.1.2,
    hΨ_c2, ?_, ?_⟩
  · intro t ht
    have h1 := hM₁_bd t ⟨ball_subset_closedBall ht.1, ball_subset_closedBall ht.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  · intro t ht
    have h2 := hM₂_bd t ⟨ball_subset_closedBall ht.1, ball_subset_closedBall ht.2⟩
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h2
    exact h2.trans (le_max_left _ _)

private lemma divisor_chart_surjective {I : Context} {g : G I} {w : W g}
    (hg : g.Good) (i : Fin I.r) (idx : Fin g.c.m)
    (z₀ : PlaneCoord) (hz₀ : z₀ ∈ disk 1)
    (z_surf : g.D.Riem 0) (hz_surf : (g.D.norm 0).ν z_surf = w.pts 0 0 i)
    (hpos0 : g.c.pos 0 idx z₀ = w.pts 0 0 i)
    (hpatch_eq : g.c.patch 0 idx z₀ = z_surf)
    (htuple0 : ∀ q : g.D.C 0, (w.tuple 0 0).map q = g.u 0 q)
    (htrans0 : IsTransverseAt 𝓘(ℝ, ℂ) (fun q => (w.tuple 0 0).map ((g.D.norm 0).ν q))
      z_surf (g.D.S.input.Dpt i))
    (c : PartialHomeomorph I.X I.V)
    (π : I.V →L[ℝ] ℝ × ℝ)
    (hc_mdiff : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) (g.u 0 (g.c.pos 0 idx z₀)))
    (hnorm_surj : Function.Surjective
      (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) (g.u 0 (g.c.pos 0 idx z₀)))))
    (htan_eq : (g.D.S.input.Dpt i).tangent (g.u 0 (g.c.pos 0 idx z₀)) =
      LinearMap.ker (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y)
        (g.u 0 (g.c.pos 0 idx z₀)))).toLinearMap)
    (Ψ : PlaneCoord × I.R → ℝ × ℝ)
    (hΨ_smooth : ContDiffAt ℝ ∞ Ψ (z₀, 0))
    (hΨ_slice : (fun z => Ψ (z, 0)) =
      (fun y => π (c y)) ∘ (g.u 0 ∘ (g.D.norm 0).ν) ∘ (g.c.patch 0 idx)) :
    Function.Surjective (partialX Ψ (z₀, 0)) := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let x₀ : I.X := g.u 0 (g.c.pos 0 idx z₀)
  have hpx_eq : partialX Ψ (z₀, 0) = fderiv ℝ (fun z => Ψ (z, 0)) z₀ := by
    have hdiffΨ : DifferentiableAt ℝ Ψ (z₀, 0) :=
      hΨ_smooth.differentiableAt (by simp)
    have hcomp := hdiffΨ.hasFDerivAt.comp z₀
      ((hasFDerivAt_id (𝕜 := ℝ) z₀).prod (hasFDerivAt_const (𝕜 := ℝ) (0 : I.R) z₀))
    have hinl : (ContinuousLinearMap.id ℝ PlaneCoord).prod (0 : PlaneCoord →L[ℝ] I.R) =
        ContinuousLinearMap.inl ℝ PlaneCoord I.R := by ext v <;> simp
    rw [hinl] at hcomp
    exact hcomp.fderiv.symm
  have hpatch_mdiff : MDifferentiableAt 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 idx) z₀ :=
    (((hg.2.1.2 0 h0Ω).2.2.2.1 idx).1.contMDiffAt
      (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hz₀))).mdifferentiableAt
      (WithTop.coe_le_coe.mpr le_top)
  have hu_mdiff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf :=
    ((hg.2.2.2.2.1.2.2 0 h0Ω).1.contMDiffAt).mdifferentiableAt (WithTop.coe_le_coe.mpr le_top)
  have hπm : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) π (c x₀) :=
    π.contDiff.contMDiff.contMDiffAt.mdifferentiableAt (WithTop.coe_le_coe.mpr le_top)
  have hπc_mdiff : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (fun y => π (c y)) x₀ :=
    hπm.comp x₀ hc_mdiff
  have hA_comp : partialX Ψ (z₀, 0) =
      (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)).comp
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf).comp
          (mfderiv 𝓘(ℝ, PlaneCoord) 𝓘(ℝ, ℂ) (g.c.patch 0 idx) z₀)) := by
    rw [hpx_eq, ← mfderiv_eq_fderiv, hΨ_slice]
    have hx₀_eq : ((g.u 0 ∘ (g.D.norm 0).ν) ∘ g.c.patch 0 idx) z₀ = x₀ := rfl
    have h1 := mfderiv_comp z₀ (hx₀_eq ▸ hπc_mdiff)
      ((hpatch_eq ▸ hu_mdiff).comp z₀ hpatch_mdiff)
    have h2 := mfderiv_comp z₀ (hpatch_eq ▸ hu_mdiff) hpatch_mdiff
    have h3 : mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, ℝ × ℝ) (fun y => π (c y)) x₀ =
        π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀) := by
      have hc3 := mfderiv_comp x₀ hπm hc_mdiff
      rw [mfderiv_eq_fderiv, π.fderiv] at hc3
      exact hc3
    rw [h1, h2, hpatch_eq, hx₀_eq, h3]
  rw [hA_comp]
  have hpatch_bij := ((hg.2.1.2 0 h0Ω).2.2.2.1 idx).2 z₀ (ball_subset_ball (by norm_num) hz₀)
  have hdu_eq : (fun q => (w.tuple 0 0).map ((g.D.norm 0).ν q)) = g.u 0 ∘ (g.D.norm 0).ν := by
    ext q; exact htuple0 ((g.D.norm 0).ν q)
  have htrans0' : IsTransverseAt 𝓘(ℝ, ℂ) (g.u 0 ∘ (g.D.norm 0).ν) z_surf (g.D.S.input.Dpt i) :=
    hdu_eq ▸ htrans0
  have htrans' : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf).toLinearMap ⊔
      LinearMap.ker (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)).toLinearMap = ⊤ := by
    have hx₀_surf : (g.u 0 ∘ (g.D.norm 0).ν) z_surf = x₀ := by
      change g.u 0 ((g.D.norm 0).ν z_surf) = g.u 0 (g.c.pos 0 idx z₀)
      rw [hz_surf, hpos0]
    change LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf).toLinearMap ⊔
      (g.D.S.input.Dpt i).tangent ((g.u 0 ∘ (g.D.norm 0).ν) z_surf) = ⊤ at htrans0'
    rw [hx₀_surf, htan_eq] at htrans0'
    exact htrans0'
  have hcomp1_surj : Function.Surjective
      ((π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)).comp
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf)) := by
    intro w_vec
    obtain ⟨v, hv⟩ := hnorm_surj w_vec
    have hv_mem : v ∈ LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf).toLinearMap ⊔
        LinearMap.ker (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)).toLinearMap := by
      rw [htrans']; trivial
    obtain ⟨u₁, ⟨s, hs⟩, u₂, hu₂, hsum⟩ := Submodule.mem_sup.mp hv_mem
    refine ⟨s, ?_⟩
    have hu₁ : ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf) s : I.V) = u₁ := hs
    have hu₂0 : (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)) u₂ = 0 := hu₂
    change (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀))
      ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, I.V) (g.u 0 ∘ (g.D.norm 0).ν) z_surf) s : I.V) = w_vec
    rw [hu₁]
    calc (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)) u₁
        = (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)) (u₁ + u₂) := by
          rw [map_add, hu₂0, add_zero]
      _ = (π.comp (mfderiv 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀)) v := by rw [hsum]
      _ = w_vec := hv
  exact hcomp1_surj.comp hpatch_bij.2.2

private lemma divisor_chart_base_point {I : Context} {g : G I} {w : W g}
    (hg : g.Good) (hw : w.Good) (i : Fin I.r) :
    ∃ (idx : Fin g.c.m) (z₀ : PlaneCoord) (z_surf : g.D.Riem 0),
      z₀ ∈ disk 1 ∧
      g.c.pos 0 idx z₀ = w.pts 0 0 i ∧
      g.c.patch 0 idx z₀ = z_surf ∧
      (g.D.norm 0).ν z_surf = w.pts 0 0 i ∧
      (w.pts 0 0 i).val ∈ g.branch i ∧
      (w.tuple 0 0).map (w.pts 0 0 i) ∈ (g.D.S.input.Dpt i).interior ∧
      IsTransverseAt 𝓘(ℝ, ℂ) (fun q => (w.tuple 0 0).map ((g.D.norm 0).ν q))
        z_surf (g.D.S.input.Dpt i) := by
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hdom0 : (0 : (w.f 0).X) ∈ w.dom 0 := by
    obtain ⟨_, r_emb, _, hr_emb, hemb⟩ := hw.2.2.2.2.1
    exact (hemb.self_of_nhds 0).1 (by simp [hr_emb.le])
  have heq0 : w.EquationAt 0 := (hw.2.2.2.2.2.self_of_nhds).2.1
  have hres0 : w.ResidueAt 0 0 ((w.f 0).F 0) := heq0.1 0 hdom0
  obtain ⟨_, hpts0, _⟩ := hres0
  obtain ⟨hbr0, hint0, z_surf, hz_surf, htrans0⟩ := hpts0 i
  have hcore0 : w.pts 0 0 i ∈ g.c.core 0 :=
    ((hg.2.2.2.2.2.2 0 h0Ω).1 i (w.pts 0 0 i) (subset_closure hbr0)).1
  have hdisks0 : w.pts 0 0 i ∈ g.c.disks 0 1 := by
    have hsub_mid : g.c.middle 0 (Real.exp (-1 / 4)) ⊆ g.c.middle 0 1 := by
      rintro q ⟨j, z, ⟨h1, h2, h3⟩, rfl⟩
      have hexp : Real.exp (-1 / 4 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
      exact ⟨j, z, ⟨h1, h2.trans_le hexp, h3.trans_le hexp⟩, rfl⟩
    exact (hg.2.1.2 0 h0Ω).2.1 (fun hm => hcore0 (hsub_mid hm))
  obtain ⟨idx, z₀, hz₀, hpos0⟩ := hdisks0
  have hpatch_eq : g.c.patch 0 idx z₀ = z_surf := by
    have hreg0 : (g.c.pos 0 idx z₀).val ∈ g.D.reg :=
      (((hg.2.1.2 0 h0Ω).2.2.2.1 idx).2 z₀ (ball_subset_ball (by norm_num) hz₀)).1
    exact (g.D.norm 0).unique_lift (g.c.patch 0 idx z₀) z_surf hreg0 (hpos0.trans hz_surf.symm)
  exact ⟨idx, z₀, z_surf, hz₀, hpos0, hpatch_eq, hz_surf, hbr0, hint0, htrans0⟩

private lemma divisor_chart_smooth_and_branch {I : Context} {g : G I}
    (hg : g.Good) (i : Fin I.r) (idx : Fin g.c.m) (z₀ : PlaneCoord) (hz₀ : z₀ ∈ disk 1)
    (hbr0 : (g.c.pos 0 idx z₀).val ∈ g.branch i)
    (c : PartialHomeomorph I.X I.V)
    (hc_smooth : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c (g.u 0 (g.c.pos 0 idx z₀)))
    (hx₀_src : g.u 0 (g.c.pos 0 idx z₀) ∈ c.source)
    (π : I.V →L[ℝ] ℝ × ℝ) :
    let F_exp : PlaneCoord × I.R → I.X := fun t =>
      g.tube.exp (g.u 0 (g.c.pos 0 idx t.1)) ((g.frame idx t.1).symm t.2)
    let Ψ : PlaneCoord × I.R → ℝ × ℝ := fun t => π (c (F_exp t))
    F_exp (z₀, 0) = g.u 0 (g.c.pos 0 idx z₀) ∧
    ContDiffAt ℝ ∞ Ψ (z₀, 0) ∧
    F_exp ⁻¹' c.source ∈ 𝓝 (z₀, (0 : I.R)) ∧
    MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y)
      (g.u 0 (g.c.pos 0 idx z₀)) ∧
    ((fun z => Ψ (z, 0)) =
      (fun y => π (c y)) ∘ (g.u 0 ∘ (g.D.norm 0).ν) ∘ (g.c.patch 0 idx)) ∧
    ∃ (Vp : Set g.D.P) (Vz : Set PlaneCoord),
      Vp ∈ 𝓝 (0 : g.D.P) ∧ Vz ∈ 𝓝 z₀ ∧
      ∀ p ∈ Vp, ∀ z ∈ Vz, g.c.fromDisk idx (p, z) ∈ g.branch i := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  have hΩ_open : IsOpen g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h0Ω : (0 : g.D.P) ∈ g.D.Ω := hg.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let x₀ : I.X := g.u 0 (g.c.pos 0 idx z₀)
  let F_sec : PlaneCoord × I.R → I.TX := fun t =>
    ⟨g.u 0 (g.c.pos 0 idx t.1), (g.frame idx t.1).symm t.2⟩
  let F_exp : PlaneCoord × I.R → I.X := fun t => g.tube.exp (F_sec t).1 (F_sec t).2
  let Ψ : PlaneCoord × I.R → ℝ × ℝ := fun t => π (c (F_exp t))
  have hF_sec_0 : F_sec (z₀, 0) = ⟨x₀, 0⟩ := by simp [F_sec, x₀]
  have hF_exp_0 : F_exp (z₀, 0) = x₀ := by
    change g.tube.exp x₀ ((g.frame idx z₀).symm 0) = x₀
    rw [map_zero]
    exact (hg.2.2.2.1.2.2.2.2.2.1 x₀).2.1
  have hF_sec_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V).tangent ∞ F_sec (z₀, 0) :=
    (hg.2.2.2.2.1.2.1 idx).contMDiffAt
      ((isOpen_ball.prod isOpen_univ).mem_nhds ⟨ball_subset_ball (by norm_num) hz₀, trivial⟩)
  have htube_src0 : F_sec (z₀, 0) ∈ g.tube.source := by
    rw [hF_sec_0]; exact (hg.2.2.2.1.2.2.2.2.2.1 x₀).1
  have hexp_smooth : ContMDiffAt 𝓘(ℝ, I.V).tangent 𝓘(ℝ, I.V) ∞
      (fun s : I.TX => g.tube.exp s.1 s.2) (F_sec (z₀, 0)) :=
    hg.2.2.2.1.2.2.1.contMDiffAt (hg.2.2.2.1.1.mem_nhds htube_src0)
  have hF_exp_smooth : ContMDiffAt 𝓘(ℝ, PlaneCoord × I.R) 𝓘(ℝ, I.V) ∞ F_exp (z₀, 0) :=
    hexp_smooth.comp (z₀, 0) hF_sec_smooth
  have hc_smooth' : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c (F_exp (z₀, 0)) := by
    rwa [hF_exp_0]
  have hΨ_smooth : ContDiffAt ℝ ∞ Ψ (z₀, 0) :=
    contMDiffAt_iff_contDiffAt.mp
      (π.contDiff.contMDiff.contMDiffAt.comp (z₀, 0)
        (hc_smooth'.comp (z₀, 0) hF_exp_smooth))
  have hsrc_nhds : F_exp ⁻¹' c.source ∈ 𝓝 (z₀, (0 : I.R)) :=
    hF_exp_smooth.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hF_exp_0 ▸ hx₀_src))
  have hfrom_cont : ContinuousAt (g.c.fromDisk idx) (0, z₀) := by
    have hmem : ((0 : g.D.P), z₀) ∈ g.D.Ω ×ˢ disk 2 :=
      ⟨h0Ω, ball_subset_ball (by norm_num) hz₀⟩
    exact (hg.2.1.1 idx).2.2.1.continuousOn.continuousAt
      ((hΩ_open.prod isOpen_ball).mem_nhds hmem)
  have hbr_nhds : g.c.fromDisk idx ⁻¹' g.branch i ∈ 𝓝 ((0 : g.D.P), z₀) :=
    hfrom_cont.preimage_mem_nhds ((hg.2.2.2.2.2.1 i).1.mem_nhds hbr0)
  rw [nhds_prod_eq, Filter.mem_prod_iff] at hbr_nhds
  obtain ⟨Vp, hVp, Vz, hVz, hV_sub⟩ := hbr_nhds
  have hΨ_slice : (fun z => Ψ (z, 0)) =
      (fun y => π (c y)) ∘ (g.u 0 ∘ (g.D.norm 0).ν) ∘ (g.c.patch 0 idx) := by
    funext z
    simp only [Ψ, F_exp, F_sec, Function.comp_apply, map_zero]
    rw [(hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 (g.c.pos 0 idx z))).2.1]
  have hc_mdiff : MDifferentiableAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) (fun y => c y) x₀ :=
    hc_smooth.mdifferentiableAt (WithTop.coe_le_coe.mpr le_top)
  exact ⟨hF_exp_0, hΨ_smooth, hsrc_nhds, hc_mdiff, hΨ_slice, Vp, Vz, hVp, hVz,
    fun p hp z hz => hV_sub ⟨hp, hz⟩⟩

/-- Construct the `p`-independent divisor chart around the `i`-th marked point at `(p = 0, ξ = 0)`. -/
theorem exists_divisor_chart {I : Context} {g : G I} {w : W g}
    (hg : g.Good) (hw : w.Good) (i : Fin I.r) :
    Nonempty (DivisorChartData g i) := by
  letI : IsManifold 𝓘(ℝ, I.V) ∞ I.X := I.J.ac.manifold
  letI : FiniteDimensional ℝ I.V := I.J.ac.finite
  obtain ⟨idx, z₀, z_surf, hz₀, hpos0, hpatch_eq, hz_surf, hbr0, hint0, htrans0⟩ :=
    divisor_chart_base_point hg hw i
  have htuple0 : ∀ q : g.D.C 0, (w.tuple 0 0).map q = g.u 0 q := fun q => by
    simp only [W.tuple, map_zero, Pi.zero_apply]
    exact (hg.2.2.2.1.2.2.2.2.2.1 (g.u 0 q)).2.1
  let x₀ : I.X := g.u 0 (g.c.pos 0 idx z₀)
  have hx₀_int : x₀ ∈ (g.D.S.input.Dpt i).interior := by
    have : x₀ = (w.tuple 0 0).map (w.pts 0 0 i) := by
      change g.u 0 (g.c.pos 0 idx z₀) = (w.tuple 0 0).map (w.pts 0 0 i)
      rw [htuple0, hpos0]
    rwa [this]
  obtain ⟨c, hc_atlas, hx₀_src, π, _, hnorm_surj, htan_eq, hchart_cases⟩ :=
    (g.D.S.input.Dpt i).localModel x₀ hx₀_int.1
  have hchart_int : ∀ y ∈ c.source,
      (y ∈ (g.D.S.input.Dpt i).carrier ↔ π (c y) = 0) ∧ y ∉ (g.D.S.input.Dpt i).bdry := by
    rcases hchart_cases with ⟨_, h⟩ | ⟨hbd, _⟩
    · exact h
    · exact absurd hbd hx₀_int.2
  have hbr0' : (g.c.pos 0 idx z₀).val ∈ g.branch i := by rw [hpos0]; exact hbr0
  have hc_smooth : ContMDiffAt 𝓘(ℝ, I.V) 𝓘(ℝ, I.V) ∞ c x₀ :=
    contMDiffAt_of_mem_maximalAtlas hc_atlas hx₀_src
  obtain ⟨hF_exp_0, hΨ_smooth, hsrc_nhds, hc_mdiff, hΨ_slice, Vp, Vz, hVp, hVz, hV_sub⟩ :=
    divisor_chart_smooth_and_branch hg i idx z₀ hz₀ hbr0' c hc_smooth hx₀_src π
  let F_exp : PlaneCoord × I.R → I.X := fun t =>
    g.tube.exp (g.u 0 (g.c.pos 0 idx t.1)) ((g.frame idx t.1).symm t.2)
  let Ψ : PlaneCoord × I.R → ℝ × ℝ := fun t => π (c (F_exp t))
  have hΨ₀ : Ψ (z₀, 0) = 0 := by
    have hF_exp_0' : F_exp (z₀, 0) = x₀ := hF_exp_0
    change π (c (F_exp (z₀, 0))) = 0
    rw [hF_exp_0']
    exact (hchart_int x₀ hx₀_src).1.mp hx₀_int.1
  obtain ⟨ρ₀, δ₀, M₁, M₂, hρ₀, hδ₀, hM₁, hM₂, hsub_disk, hsub_Vz, hsub_src,
      hΨ_c2, hΨ_d1, hΨ_d2⟩ :=
    divisor_chart_c2_bounds z₀ hz₀ Ψ hΨ_smooth (F_exp ⁻¹' c.source) hsrc_nhds Vz hVz
  have hA_surj : Function.Surjective (partialX Ψ (z₀, 0)) :=
    divisor_chart_surjective hg i idx z₀ hz₀ z_surf hz_surf hpos0 hpatch_eq htuple0 htrans0
      c π hc_mdiff hnorm_surj htan_eq Ψ hΨ_smooth hΨ_slice
  obtain ⟨A, hΨ_A⟩ := exists_cle_of_surjective (partialX Ψ (z₀, 0)) hA_surj
  refine ⟨{
    idx := idx
    z₀ := z₀
    hz₀ := hz₀
    ρ₀ := ρ₀
    δ₀ := δ₀
    M₁ := M₁
    M₂ := M₂
    hρ₀ := hρ₀
    hδ₀ := hδ₀
    hM₁ := hM₁
    hM₂ := hM₂
    hsub := hsub_disk
    Ψ := Ψ
    A := A
    hΨ₀ := hΨ₀
    hΨ_c2 := hΨ_c2
    hΨ_A := hΨ_A
    hΨ_d1 := hΨ_d1
    hΨ_d2 := hΨ_d2
    hΨ_iff := fun t ht => by
      have hc_t := hchart_int (F_exp t) (hsub_src ht)
      exact ⟨fun h => hc_t.1.mp h.1, fun h => ⟨hc_t.1.mpr h, hc_t.2⟩⟩
    hbranch := by
      filter_upwards [hVp] with p hp z hz
      exact hV_sub p hp z (hsub_Vz hz)
  }⟩

end DivisorChart

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.GeometricFamily.Residual.Diff.Points
