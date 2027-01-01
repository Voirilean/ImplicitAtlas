import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Surjectivity
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.TangentKer

/-!
# Moving Incidence Points via the Implicit Function Theorem

Constructs continuous moving incidence points `pts w i` on an open neighborhood `B_pts ∋ 0`
satisfying fibre projection, smoothness, interior incidence, and transversality.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2500000

section MovingPts
variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Continuous moving incidence points on an open neighborhood `B_pts ⊆ pde.B_pde` of `0`. -/
structure MovingPtsData (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) where
  B_pts : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
  isOpen_B_pts : IsOpen B_pts
  zero_mem_B_pts : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_pts
  B_pts_sub : B_pts ⊆ pde.B_pde
  pts : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) →
    Fin (∑ i, (α i).r) → setup.S.P.T
  pts_zero : ∀ i, pts 0 i = (setup.S.center.pts i).val
  pts_cont : ∀ i, ContinuousOn (fun w => pts w i) B_pts
  pts_proj : ∀ w ∈ B_pts, ∀ i, setup.S.P.F.proj (pts w i) = geom.b w
  pts_smooth : ∀ w ∈ B_pts, ∀ i,
    pts w i ∈ setup.S.P.F.smoothLocus
      𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))
  pts_interior : ∀ w ∈ B_pts, ∀ i,
    geom.U (w, pts w i) ∈ (setup.S.input.Dpt i).interior
  pts_transverse : ∀ w ∈ B_pts, ∀ i,
    ∃ z, ((setup.S.P.geom.norm (geom.b w)).ν z).val = pts w i ∧
      AN.IsTransverseAt 𝓘(ℝ, ℂ)
        (fun q => geom.U (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val))
        z (setup.S.input.Dpt i)

private lemma exists_movingPt_single (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom)
    (hcenter : setup.S.center.IsModuliPoint setup.S.input)
    (i : Fin (∑ j, (α j).r)) :
    ∃ (B_i : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E))
      (pt_i : (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) → setup.S.P.T),
      IsOpen B_i ∧ (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_i ∧
      B_i ⊆ pde.B_pde ∧ pt_i 0 = (setup.S.center.pts i).val ∧
      ContinuousOn pt_i B_i ∧
      (∀ w ∈ B_i, setup.S.P.F.proj (pt_i w) = geom.b w) ∧
      (∀ w ∈ B_i, pt_i w ∈ setup.S.P.F.smoothLocus
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ∧
      (∀ w ∈ B_i, geom.U (w, pt_i w) ∈ (setup.S.input.Dpt i).interior) ∧
      (∀ w ∈ B_i, ∃ z, ((setup.S.P.geom.norm (geom.b w)).ν z).val = pt_i w ∧
        AN.IsTransverseAt 𝓘(ℝ, ℂ)
          (fun q => geom.U (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val))
          z (setup.S.input.Dpt i)) := by
  let E_tot := BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E
  letI := setup.S.P.geom.base
  letI := setup.S.P.geom.total
  let D := setup.S.input.Dpt i
  letI : IsManifold 𝓘(ℝ, V) ∞ X := D.manifold
  let p₀ : setup.S.P.T := (setup.S.center.pts i).val
  have hp₀_proj : setup.S.P.F.proj p₀ = setup.S.s := (setup.S.center.pts i).property
  have hp₀_sm := hcenter.1 i
  let y₀ : X := geom.U (0, p₀)
  have hy₀_eq : y₀ = setup.S.center.map (setup.S.center.pts i) := U_zero geom (setup.S.center.pts i)
  have hy₀_int : y₀ ∈ D.interior := hy₀_eq ▸ hcenter.2.2.2.2.1 i
  obtain ⟨Jtriv⟩ := exists_jointFibreTriv setup.S.P setup.S.s p₀ hp₀_proj hp₀_sm
  obtain ⟨N_ext, G, h0p₀_N, hG_ext⟩ :=
    geom.extends_on 0 geom.zero_mem_B_geom p₀ (by rw [b_zero]; exact hp₀_proj)
  obtain ⟨c, hc_atlas, hy₀_c, p_lin, hp_surj, _, htan_y₀, hcases⟩ := D.localModel y₀ hy₀_int.1
  have hmod : ∀ y ∈ c.source, (y ∈ D.carrier ↔ p_lin (c y) = 0) ∧ y ∉ D.bdry :=
    hcases.elim (fun h => h.2) (fun h => (hy₀_int.2 h.1).elim)
  let φ_pair : E_tot × ℂ → E_tot × setup.S.P.T := fun wz => (wz.1, Jtriv.Φ (geom.b wz.1, wz.2))
  let F_i : E_tot × ℂ → ℝ × ℝ := fun wz => p_lin (c (G (φ_pair wz)))
  let U₀ : Set (E_tot × ℂ) := (pde.B_pde ∩ geom.b ⁻¹' Jtriv.U_B) ×ˢ ball (0 : ℂ) Jtriv.R
  have hU₀_open : IsOpen U₀ :=
    ((geom.contMDiffOn_b.continuousOn.mono pde.B_pde_sub).isOpen_inter_preimage
      pde.isOpen_B_pde Jtriv.U_B_open).prod isOpen_ball
  have h00_U₀ : ((0 : E_tot), (0 : ℂ)) ∈ U₀ :=
    ⟨⟨pde.zero_mem_B_pde, by show geom.b 0 ∈ Jtriv.U_B; rw [b_zero]; exact Jtriv.b₀_mem⟩,
      Metric.mem_ball_self Jtriv.R_pos⟩
  have hφ_c1 : ContMDiffOn (𝓘(ℝ, E_tot).prod 𝓘(ℝ, ℂ))
      (𝓘(ℝ, E_tot).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) 1 φ_pair U₀ :=
    contMDiffOn_fst.prod_mk <| (Jtriv.Φ_smooth.of_le (by simp)).comp
      (((geom.contMDiffOn_b.mono pde.B_pde_sub).comp contMDiffOn_fst (fun _ h => h.1.1)).prod_mk
        contMDiffOn_snd) (fun _ h => ⟨h.1.2, h.2⟩)
  let U₁ : Set (E_tot × ℂ) := U₀ ∩ φ_pair ⁻¹' N_ext
  have hU₁_open : IsOpen U₁ := hφ_c1.continuousOn.isOpen_inter_preimage hU₀_open hG_ext.1
  have hφ00 : φ_pair (0, 0) = (0, p₀) := by simp [φ_pair, b_zero, Jtriv.Φ_center]
  have h00_U₁ : ((0 : E_tot), (0 : ℂ)) ∈ U₁ :=
    ⟨h00_U₀, by show φ_pair (0, 0) ∈ N_ext; rw [hφ00]; exact h0p₀_N⟩
  have hGφ_c1 : ContMDiffOn (𝓘(ℝ, E_tot).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, V) 1 (G ∘ φ_pair) U₁ :=
    hG_ext.2.1.comp (hφ_c1.mono inter_subset_left) (fun _ h => h.2)
  let Ω_dom : Set (E_tot × ℂ) := U₁ ∩ (G ∘ φ_pair) ⁻¹' c.source
  have hΩ_open : IsOpen Ω_dom := hGφ_c1.continuousOn.isOpen_inter_preimage hU₁_open c.open_source
  have hGφ00 : G (φ_pair (0, 0)) = y₀ := by
    rw [hφ00]
    exact hG_ext.2.2 ((0 : E_tot), p₀) h0p₀_N geom.zero_mem_B_geom (by rw [b_zero]; exact hp₀_proj)
  have h00_Ω : ((0 : E_tot), (0 : ℂ)) ∈ Ω_dom :=
    ⟨h00_U₁, by show G (φ_pair (0, 0)) ∈ c.source; rw [hGφ00]; exact hy₀_c⟩
  have hFi_c1 : ContDiffOn ℝ 1 F_i Ω_dom := by
    have h1 : ContMDiffOn (𝓘(ℝ, E_tot).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℝ) 1 F_i Ω_dom :=
      p_lin.contDiff.contMDiff.comp_contMDiffOn
        (((contMDiffOn_of_mem_maximalAtlas hc_atlas).1.of_le (by simp)).comp
          (hGφ_c1.mono inter_subset_left) (fun _ h => h.2))
    exact contMDiffOn_iff_contDiffOn.mp
      (h1.comp (contDiff_fst.contMDiff.prod_mk contDiff_snd.contMDiff).contMDiffOn (fun _ h => h))
  have hFi00 : F_i (0, 0) = 0 := by
    change p_lin (c (G (φ_pair (0, 0)))) = 0; rw [hGφ00]; exact (hmod y₀ hy₀_c).1.mp hy₀_int.1
  let B₀ : ℂ →L[ℝ] ℝ × ℝ := (fderiv ℝ F_i (0, 0)).comp (ContinuousLinearMap.inr ℝ E_tot ℂ)
  have hB₀_surj : Function.Surjective B₀ := by
    obtain ⟨q₀, hq₀_eq, hq₀_trans⟩ := hcenter.2.2.2.2.2.1 i
    obtain ⟨ψ₀, hψ₀_eq, hψ₀_hol, hψ₀_surj⟩ :=
      Jtriv.toLocalFibreTriv.lift_norm_hol setup.hol_P Jtriv.b₀_mem
    have hψ₀0 : ψ₀ 0 = q₀ := by
      apply (setup.S.P.geom.norm setup.S.s).unique_lift
      · rw [hψ₀_eq 0 (Metric.mem_ball_self Jtriv.R_pos), Jtriv.Φ_center]; exact hp₀_sm
      · rw [show (setup.S.P.geom.norm setup.S.s).ν q₀ = setup.S.center.pts i from hq₀_eq]
        exact Subtype.ext (by rw [hψ₀_eq 0 (Metric.mem_ball_self Jtriv.R_pos), Jtriv.Φ_center])
    let u₀ : (setup.S.P.geom.norm setup.S.s).surface.carrier → X :=
      fun q => setup.S.center.map ((setup.S.P.geom.norm setup.S.s).ν q)
    have hev : (fun ζ : ℂ => F_i (0, ζ)) =ᶠ[𝓝 (0 : ℂ)] (fun ζ => p_lin (c (u₀ (ψ₀ ζ)))) := by
      filter_upwards [(hΩ_open.preimage (continuous_const.prod_mk continuous_id)).mem_nhds h00_Ω] with ζ hζ
      have hG_eq : G (φ_pair (0, ζ)) = geom.U (0, Jtriv.Φ (setup.S.s, ζ)) := by
        simpa [φ_pair, b_zero] using hG_ext.2.2 ((0 : E_tot), Jtriv.Φ (geom.b 0, ζ)) hζ.1.2
          geom.zero_mem_B_geom (Jtriv.Φ_proj _ hζ.1.1.1.2 _ hζ.1.1.2)
      have hU_eq : geom.U (0, Jtriv.Φ (setup.S.s, ζ)) = u₀ (ψ₀ ζ) := by
        rw [← hψ₀_eq ζ hζ.1.1.2]; exact U_zero geom ((setup.S.P.geom.norm setup.S.s).ν (ψ₀ ζ))
      simp only [F_i, hG_eq, hU_eq]
    have hB₀_eq : B₀ = fderiv ℝ (fun ζ => p_lin (c (u₀ (ψ₀ ζ)))) 0 := by
      have hcomp : HasFDerivAt (fun ζ : ℂ => F_i (0, ζ)) B₀ 0 :=
        ((hFi_c1.contDiffAt (hΩ_open.mem_nhds h00_Ω)).differentiableAt (by simp)).hasFDerivAt.comp
          0 ((hasFDerivAt_const _ 0).prod (hasFDerivAt_id 0))
      rw [← hcomp.fderiv, hev.fderiv_eq]
    rw [hB₀_eq]
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₀ 0 :=
      ((contMDiffOn_real_of_complex hψ₀_hol).contMDiffAt
        (isOpen_ball.mem_nhds (Metric.mem_ball_self Jtriv.R_pos))).mdifferentiableAt (by simp)
    have hu₀_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ (ψ₀ 0) :=
      hcenter.2.1.mdifferentiable (by simp) (ψ₀ 0)
    have hu₀_val : u₀ (ψ₀ 0) = y₀ := by
      rw [hψ₀0]; change setup.S.center.map ((setup.S.input.geometry.norm setup.S.center.base).ν q₀) = y₀
      rw [hq₀_eq, hy₀_eq]
    have hc_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c (u₀ (ψ₀ 0)) :=
      ((contMDiffOn_of_mem_maximalAtlas hc_atlas).1.contMDiffAt
        (c.open_source.mem_nhds (hu₀_val ▸ hy₀_c))).mdifferentiableAt (by simp)
    have hp_c_surj : Function.Surjective (p_lin.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y₀)).toLinearMap :=
      hp_surj.comp (mfderiv_chart_surjective hc_atlas hy₀_c)
    have htan_y₀' : D.tangent y₀ = LinearMap.ker (p_lin.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y₀)).toLinearMap := htan_y₀
    have htrans_surj : Function.Surjective
        ((p_lin.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c y₀)).toLinearMap.comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ q₀).toLinearMap) := by
      rw [← sup_ker_eq_top_iff_surjective hp_c_surj, ← htan_y₀']
      have hq₀_tr' : LinearMap.range (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ q₀).toLinearMap ⊔ D.tangent (u₀ q₀) = ⊤ :=
        hq₀_trans
      rwa [show u₀ q₀ = y₀ from hψ₀0 ▸ hu₀_val] at hq₀_tr'
    have hfd : fderiv ℝ (fun ζ => p_lin (c (u₀ (ψ₀ ζ)))) 0 =
        p_lin.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u₀ (ψ₀ 0))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ (ψ₀ 0)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₀ 0))) := by
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, ℝ × ℝ)) 0
        p_lin.differentiableAt.mdifferentiableAt (hc_md.comp 0 (hu₀_md.comp 0 hψ_md))
      rw [mfderiv_comp 0 hc_md (hu₀_md.comp 0 hψ_md), mfderiv_comp 0 hu₀_md hψ_md,
        mfderiv_eq_fderiv, mfderiv_eq_fderiv, p_lin.fderiv] at h1
      simpa [Function.comp, ContinuousLinearMap.comp_assoc] using h1
    rw [hfd]
    have hmid : Function.Surjective
        (p_lin.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u₀ (ψ₀ 0))).comp
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ (ψ₀ 0)))) := by
      intro b; obtain ⟨v, hv⟩ := htrans_surj b; refine ⟨v, ?_⟩
      generalize hq : ψ₀ 0 = q at hψ₀0 hu₀_val ⊢; subst hψ₀0
      change p_lin (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u₀ q) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u₀ q v)) = b
      rw [hu₀_val]; exact hv
    exact hmid.comp (hψ₀_surj 0 (Metric.mem_ball_self Jtriv.R_pos))
  have hB₀_bij : Function.Bijective B₀.toLinearMap :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).mpr hB₀_surj, hB₀_surj⟩
  let eB : ℂ ≃L[ℝ] ℝ × ℝ := (LinearEquiv.ofBijective B₀.toLinearMap hB₀_bij).toContinuousLinearEquiv
  let A₀ : E_tot →L[ℝ] ℝ × ℝ := (fderiv ℝ F_i (0, 0)).comp (ContinuousLinearMap.inl ℝ E_tot ℂ)
  have hAB : ∀ wz : E_tot × ℂ, fderiv ℝ F_i (0, 0) wz = A₀ wz.1 + B₀ wz.2 := fun wz => by
    conv_lhs => rw [show wz = (wz.1, 0) + (0, wz.2) from Prod.ext (by simp) (by simp)]
    rw [map_add]; rfl
  let eL : (E_tot × ℂ) ≃L[ℝ] (E_tot × (ℝ × ℝ)) :=
    ContinuousLinearEquiv.equivOfInverse
      ((ContinuousLinearMap.fst ℝ E_tot ℂ).prod (fderiv ℝ F_i (0, 0)))
      ((ContinuousLinearMap.fst ℝ E_tot (ℝ × ℝ)).prod
        (eB.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ E_tot (ℝ × ℝ) - A₀.comp (ContinuousLinearMap.fst ℝ E_tot (ℝ × ℝ)))))
      (fun wz => Prod.ext rfl (by
        change eB.symm (fderiv ℝ F_i (0, 0) wz - A₀ wz.1) = wz.2
        rw [hAB, add_sub_cancel_left]; exact eB.symm_apply_apply wz.2))
      (fun wy => Prod.ext rfl (by
        change fderiv ℝ F_i (0, 0) (wy.1, eB.symm (wy.2 - A₀ wy.1)) = wy.2
        rw [hAB]; change A₀ wy.1 + eB (eB.symm (wy.2 - A₀ wy.1)) = wy.2
        rw [eB.apply_symm_apply, add_sub_cancel]))
  let Ψ_i : E_tot × ℂ → E_tot × (ℝ × ℝ) := fun wz => (wz.1, F_i wz)
  have hΨ_strict : HasStrictFDerivAt Ψ_i (eL : _ →L[ℝ] _) (0, 0) :=
    hasStrictFDerivAt_fst.prod ((hFi_c1.contDiffAt (hΩ_open.mem_nhds h00_Ω)).hasStrictFDerivAt (by simp))
  let hinv := hΨ_strict.toPartialHomeomorph Ψ_i
  have h00_src : ((0 : E_tot), (0 : ℂ)) ∈ hinv.source := hΨ_strict.mem_toPartialHomeomorph_source
  have hΨ0 : Ψ_i (0, 0) = ((0 : E_tot), ((0 : ℝ), (0 : ℝ))) := Prod.ext rfl hFi00
  have h00_tgt : ((0 : E_tot), ((0 : ℝ), (0 : ℝ))) ∈ hinv.target := hΨ0 ▸ hinv.map_source h00_src
  have hsymm0 : hinv.symm ((0 : E_tot), ((0 : ℝ), (0 : ℝ))) = ((0 : E_tot), (0 : ℂ)) := by
    rw [← hΨ0]; exact hinv.left_inv h00_src
  let detFn : E_tot × ℂ → ℝ := fun wz => det2 ((fderiv ℝ F_i wz).comp (ContinuousLinearMap.inr ℝ E_tot ℂ))
  have hdet_cont : ContinuousOn detFn Ω_dom :=
    (continuous_det2.comp ((ContinuousLinearMap.compL ℝ ℂ (E_tot × ℂ) (ℝ × ℝ)).flip
      (ContinuousLinearMap.inr ℝ E_tot ℂ) |>.continuous)).comp_continuousOn
      (hFi_c1.continuousOn_fderiv_of_isOpen hΩ_open le_rfl)
  let Ω_good : Set (E_tot × ℂ) := Ω_dom ∩ detFn ⁻¹' {r : ℝ | r ≠ 0}
  have hΩ_good_open : IsOpen Ω_good := hdet_cont.isOpen_inter_preimage hΩ_open isOpen_ne
  let B_i : Set E_tot := {w : E_tot | (w, ((0 : ℝ), (0 : ℝ))) ∈ hinv.target ∧
    hinv.symm (w, ((0 : ℝ), (0 : ℝ))) ∈ Ω_good}
  have hBi_open : IsOpen B_i :=
    (hinv.continuousOn_symm.isOpen_inter_preimage hinv.open_target hΩ_good_open).preimage
      (continuous_id.prod_mk continuous_const)
  have h0_Bi : (0 : E_tot) ∈ B_i :=
    ⟨h00_tgt, by show hinv.symm (0, (0, 0)) ∈ Ω_good; rw [hsymm0]; exact ⟨h00_Ω, det2_ne_zero_of_surjective B₀ hB₀_surj⟩⟩
  let ζ_i : E_tot → ℂ := fun w => (hinv.symm (w, ((0 : ℝ), (0 : ℝ)))).2
  let pt_i : E_tot → setup.S.P.T := fun w => Jtriv.Φ (geom.b w, ζ_i w)
  have hsymm_eq : ∀ w ∈ B_i, hinv.symm (w, ((0 : ℝ), (0 : ℝ))) = (w, ζ_i w) := fun w hw => by
    have hfst : (hinv.symm (w, ((0 : ℝ), (0 : ℝ)))).1 = w := congrArg Prod.fst (hinv.right_inv hw.1)
    exact Prod.ext hfst rfl
  have hmem_Ω : ∀ w ∈ B_i, (w, ζ_i w) ∈ Ω_good := fun w hw => by rw [← hsymm_eq w hw]; exact hw.2
  have hFi_zero : ∀ w ∈ B_i, F_i (w, ζ_i w) = 0 := fun w hw => by
    have h1 : F_i (hinv.symm (w, ((0 : ℝ), (0 : ℝ)))) = (0, 0) := congrArg Prod.snd (hinv.right_inv hw.1)
    rwa [hsymm_eq w hw] at h1
  refine ⟨B_i, pt_i, hBi_open, h0_Bi, fun w hw => (hmem_Ω w hw).1.1.1.1.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Jtriv.Φ (geom.b 0, (hinv.symm ((0 : E_tot), ((0 : ℝ), (0 : ℝ)))).2) = p₀
    rw [b_zero, hsymm0]; exact Jtriv.Φ_center
  · exact Jtriv.Φ_cont.comp
      (((geom.contMDiffOn_b.continuousOn.mono pde.B_pde_sub).mono
        (fun w hw => (hmem_Ω w hw).1.1.1.1.1)).prod
        (continuous_snd.comp_continuousOn
          (hinv.continuousOn_symm.comp (continuous_id.prod_mk continuous_const).continuousOn
            (fun w hw => hw.1))))
      (fun w hw => ⟨(hmem_Ω w hw).1.1.1.1.2, (hmem_Ω w hw).1.1.1.2⟩)
  · intro w hw; exact Jtriv.Φ_proj _ (hmem_Ω w hw).1.1.1.1.2 _ (hmem_Ω w hw).1.1.1.2
  · intro w hw; exact Jtriv.W_T_smooth (Jtriv.Φ_mem _ (hmem_Ω w hw).1.1.1.1.2 _ (hmem_Ω w hw).1.1.1.2)
  · intro w hw
    have hΩ := (hmem_Ω w hw).1
    have hGU : G (φ_pair (w, ζ_i w)) = geom.U (w, pt_i w) :=
      hG_ext.2.2 (w, pt_i w) hΩ.1.2 (pde.B_pde_sub hΩ.1.1.1.1) (Jtriv.Φ_proj _ hΩ.1.1.1.2 _ hΩ.1.1.2)
    have hU_c : geom.U (w, pt_i w) ∈ c.source := hGU ▸ hΩ.2
    exact ⟨(hmod _ hU_c).1.mpr (by rw [← hGU]; exact hFi_zero w hw), (hmod _ hU_c).2⟩
  · intro w hw
    have hΩ := (hmem_Ω w hw).1
    obtain ⟨ψ_w, hψ_eq, hψ_hol, _⟩ := Jtriv.toLocalFibreTriv.lift_norm_hol setup.hol_P hΩ.1.1.1.2
    refine ⟨ψ_w (ζ_i w), hψ_eq (ζ_i w) hΩ.1.1.2, ?_⟩
    let u_w : (setup.S.P.geom.norm (geom.b w)).surface.carrier → X :=
      fun q => geom.U (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val)
    let y_w : X := geom.U (w, pt_i w)
    have hGU : G (φ_pair (w, ζ_i w)) = y_w :=
      hG_ext.2.2 (w, pt_i w) hΩ.1.2 (pde.B_pde_sub hΩ.1.1.1.1) (Jtriv.Φ_proj _ hΩ.1.1.1.2 _ hΩ.1.1.2)
    have hyw_c : y_w ∈ c.source := hGU ▸ hΩ.2
    have hyw_D : y_w ∈ D.carrier := (hmod y_w hyw_c).1.mpr (by rw [← hGU]; exact hFi_zero w hw)
    have huw_val : u_w (ψ_w (ζ_i w)) = y_w := by simp only [u_w, hψ_eq (ζ_i w) hΩ.1.1.2, y_w, pt_i]
    have huw_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u_w (ψ_w (ζ_i w)) := by
      have hν_sm : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, E_tot).prod 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) ∞
          (fun q => (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val)) :=
        contMDiff_const.prod_mk (setup.S.P.geom.norm (geom.b w)).smooth
      have hmemN : (w, ((setup.S.P.geom.norm (geom.b w)).ν (ψ_w (ζ_i w))).val) ∈ N_ext := by
        rw [hψ_eq (ζ_i w) hΩ.1.1.2]; exact hΩ.1.2
      have hG_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 1
          (fun q => G (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val)) (ψ_w (ζ_i w)) :=
        (hG_ext.2.1.contMDiffAt (hG_ext.1.mem_nhds hmemN)).comp (ψ_w (ζ_i w))
          (hν_sm.contMDiffAt.of_le (by simp))
      have hev_u : u_w =ᶠ[𝓝 (ψ_w (ζ_i w))]
          (fun q => G (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val)) := by
        filter_upwards [(hG_ext.1.preimage hν_sm.continuous).mem_nhds hmemN] with q hq
        exact (hG_ext.2.2 (w, ((setup.S.P.geom.norm (geom.b w)).ν q).val) hq
          (pde.B_pde_sub hΩ.1.1.1.1) ((setup.S.P.geom.norm (geom.b w)).ν q).property).symm
      exact (hG_at.congr_of_eventuallyEq hev_u).mdifferentiableAt (by simp)
    have hψ_md : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ_w (ζ_i w) :=
      ((contMDiffOn_real_of_complex hψ_hol).contMDiffAt
        (isOpen_ball.mem_nhds hΩ.1.1.2)).mdifferentiableAt (by simp)
    have hc_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) c (u_w (ψ_w (ζ_i w))) :=
      ((contMDiffOn_of_mem_maximalAtlas hc_atlas).1.contMDiffAt
        (c.open_source.mem_nhds (huw_val ▸ hyw_c))).mdifferentiableAt (by simp)
    have hBw_surj : Function.Surjective
        ((fderiv ℝ F_i (w, ζ_i w)).comp (ContinuousLinearMap.inr ℝ E_tot ℂ)) :=
      surjective_of_det2_ne_zero _ (hmem_Ω w hw).2
    have hev_F : (fun ζ : ℂ => F_i (w, ζ)) =ᶠ[𝓝 (ζ_i w)] (fun ζ => p_lin (c (u_w (ψ_w ζ)))) := by
      filter_upwards [(hΩ_open.preimage (continuous_const.prod_mk continuous_id)).mem_nhds hΩ] with ζ hζ
      have h1 := hG_ext.2.2 (w, Jtriv.Φ (geom.b w, ζ)) hζ.1.2 (pde.B_pde_sub hζ.1.1.1.1)
        (Jtriv.Φ_proj _ hζ.1.1.1.2 _ hζ.1.1.2)
      simp only [F_i, φ_pair, h1, u_w, hψ_eq ζ hζ.1.1.2]
    have hfd_w : (fderiv ℝ F_i (w, ζ_i w)).comp (ContinuousLinearMap.inr ℝ E_tot ℂ) =
        p_lin.comp ((mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u_w (ψ_w (ζ_i w)))).comp
          ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, V) u_w (ψ_w (ζ_i w))).comp
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ_w (ζ_i w)))) := by
      have hcomp : HasFDerivAt (fun ζ : ℂ => F_i (w, ζ))
          ((fderiv ℝ F_i (w, ζ_i w)).comp (ContinuousLinearMap.inr ℝ E_tot ℂ)) (ζ_i w) :=
        ((hFi_c1.contDiffAt (hΩ_open.mem_nhds hΩ)).differentiableAt (by simp)).hasFDerivAt.comp
          (ζ_i w) ((hasFDerivAt_const _ (ζ_i w)).prod (hasFDerivAt_id (ζ_i w)))
      rw [← hcomp.fderiv, hev_F.fderiv_eq]
      have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, ℝ × ℝ)) (ζ_i w)
        p_lin.differentiableAt.mdifferentiableAt (hc_md.comp (ζ_i w) (huw_md.comp (ζ_i w) hψ_md))
      rw [mfderiv_comp (ζ_i w) hc_md (huw_md.comp (ζ_i w) hψ_md),
        mfderiv_comp (ζ_i w) huw_md hψ_md, mfderiv_eq_fderiv, mfderiv_eq_fderiv, p_lin.fderiv] at h1
      simpa [Function.comp, ContinuousLinearMap.comp_assoc] using h1
    rw [hfd_w] at hBw_surj
    have hp_c_surj : Function.Surjective
        (p_lin.comp (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) c (u_w (ψ_w (ζ_i w))))).toLinearMap := by
      rw [huw_val]; exact hp_surj.comp (mfderiv_chart_surjective hc_atlas hyw_c)
    have huw_c : u_w (ψ_w (ζ_i w)) ∈ c.source := by rw [huw_val]; exact hyw_c
    have huw_D : u_w (ψ_w (ζ_i w)) ∈ D.carrier := by rw [huw_val]; exact hyw_D
    rw [AN.IsTransverseAt, codimTwo_tangent_eq_ker D hc_atlas hp_surj hmod huw_c huw_D,
      sup_ker_eq_top_iff_surjective hp_c_surj]
    exact Function.Surjective.of_comp (g := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ_w (ζ_i w)) hBw_surj

/-- Assemble continuous moving incidence points for all indices `i : Fin (∑ j, (α j).r)`. -/
theorem exists_movingPtsData (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom)
    (hcenter : setup.S.center.IsModuliPoint setup.S.input) :
    Nonempty (MovingPtsData geom pde) := by
  choose B_i pt_i hBi_open h0_Bi hBi_sub hpt0 hpt_cont hpt_proj hpt_sm hpt_int hpt_tr using
    exists_movingPt_single geom pde hcenter
  let B_pts : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :=
    pde.B_pde ∩ ⋂ i, B_i i
  refine ⟨{
    B_pts := B_pts, isOpen_B_pts := pde.isOpen_B_pde.inter (isOpen_iInter_of_finite hBi_open)
    zero_mem_B_pts := ⟨pde.zero_mem_B_pde, mem_iInter.mpr h0_Bi⟩, B_pts_sub := inter_subset_left
    pts := fun w i => pt_i i w, pts_zero := hpt0
    pts_cont := fun i => (hpt_cont i).mono (fun _ hw => mem_iInter.mp hw.2 i)
    pts_proj := fun w hw i => hpt_proj i w (mem_iInter.mp hw.2 i)
    pts_smooth := fun w hw i => hpt_sm i w (mem_iInter.mp hw.2 i)
    pts_interior := fun w hw i => hpt_int i w (mem_iInter.mp hw.2 i)
    pts_transverse := fun w hw i => hpt_tr i w (mem_iInter.mp hw.2 i)
  }⟩

end MovingPts

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
