import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.JointTriv

/-!
# Local Surjectivity of `triv.π_N` on Nearby Fibres

Shows that for `t` in an open neighborhood `Ω_surj ⊆ triv.Ω_B` of `0`, the projection
`triv.π_N : setup.S.P.T → setup.a.val.domain.curve.N` restricts to a surjection from
`setup.S.P.F.fibre (triv.b₀ t)` onto `setup.a.val.domain.curve.N`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2000000

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x}

/-- For `t` in an open neighborhood `Ω_surj ⊆ triv.Ω_B` of `0`, `triv.π_N` maps the fibre
`setup.S.P.F.fibre (triv.b₀ t)` surjectively onto `setup.a.val.domain.curve.N`. -/
theorem exists_open_π_N_surj (triv : SmoothFibreTriv setup) :
    ∃ Ω_surj : Set (BaseModel g (n + setup.S.stab.ℓ)),
      IsOpen Ω_surj ∧ (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_surj ∧
      Ω_surj ⊆ triv.Ω_B ∧
      ∀ t ∈ Ω_surj, ∀ z : setup.a.val.domain.curve.N,
        ∃ q : setup.S.P.F.fibre (triv.b₀ t), triv.π_N q.val = z := by
  letI : IsManifold 𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.B :=
    setup.S.P.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) ∞ setup.S.P.T :=
    setup.S.P.geom.total
  have hloc : ∀ z₀ : setup.a.val.domain.curve.N,
      ∃ (Ω_z : Set (BaseModel g (n + setup.S.stab.ℓ))) (V_z : Set setup.a.val.domain.curve.N),
        IsOpen Ω_z ∧ (0 : BaseModel g (n + setup.S.stab.ℓ)) ∈ Ω_z ∧ Ω_z ⊆ triv.Ω_B ∧
        IsOpen V_z ∧ z₀ ∈ V_z ∧
        ∀ t ∈ Ω_z, ∀ z ∈ V_z, ∃ q : setup.S.P.F.fibre (triv.b₀ t), triv.π_N q.val = z := by
    intro z₀
    let p₀ : setup.S.P.T :=
      (setup.S.P.realise setup.S.s (setup.S.iso.hom (setup.a.val.domain.curve.ν z₀))).val
    have hp₀_proj : setup.S.P.F.proj p₀ = setup.S.s :=
      (setup.S.P.realise setup.S.s _).property
    have hp₀_sm := central_fibre_smooth setup hp₀_proj
    obtain ⟨Jtriv⟩ := exists_jointFibreTriv setup.S.P setup.S.s p₀ hp₀_proj hp₀_sm
    obtain ⟨ψ, hψ_eq, hψ_hol, hψ_surj⟩ :=
      Jtriv.toLocalFibreTriv.lift_norm_hol setup.hol_P Jtriv.b₀_mem
    let H : BaseModel g (n + setup.S.stab.ℓ) × ℂ → setup.a.val.domain.curve.N :=
      fun tz => triv.π_N (Jtriv.Φ (triv.b₀ tz.1, tz.2))
    have hH0 : H (0, 0) = z₀ := by
      apply ν_injective_of_no_nodes setup
      simp only [H, triv.b₀_zero, Jtriv.Φ_center]
      exact triv.π_N_central (setup.a.val.domain.curve.ν z₀)
    let U_dom : Set (BaseModel g (n + setup.S.stab.ℓ) × ℂ) :=
      (triv.Ω_B ∩ triv.b₀ ⁻¹' Jtriv.U_B) ×ˢ ball (0 : ℂ) Jtriv.R
    have hU_open : IsOpen U_dom :=
      (triv.contMDiffOn_b₀.continuousOn.isOpen_inter_preimage triv.isOpen_Ω_B Jtriv.U_B_open).prod
        isOpen_ball
    have h00_U : ((0 : BaseModel g (n + setup.S.stab.ℓ)), (0 : ℂ)) ∈ U_dom :=
      ⟨⟨triv.zero_mem_Ω_B, by show triv.b₀ 0 ∈ Jtriv.U_B; rw [triv.b₀_zero]; exact Jtriv.b₀_mem⟩,
        Metric.mem_ball_self Jtriv.R_pos⟩
    have hH_c1 : ContMDiffOn (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
        𝓘(ℝ, ℂ) 1 H U_dom := by
      have hb_sm : ContMDiffOn (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
          (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ)) 1
          (fun tz : BaseModel g (n + setup.S.stab.ℓ) × ℂ => (triv.b₀ tz.1, tz.2)) U_dom :=
        (triv.contMDiffOn_b₀.comp contMDiffOn_fst (fun _ h => h.1.1)).prod_mk
          contMDiffOn_snd
      have hΦ_sm : ContMDiffOn (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ)) 1
          (fun tz => Jtriv.Φ (triv.b₀ tz.1, tz.2)) U_dom :=
        (Jtriv.Φ_smooth.of_le (by simp)).comp hb_sm (fun _ h => ⟨h.1.2, h.2⟩)
      refine triv.contMDiffOn_π_N.comp hΦ_sm (fun tz htz => ?_)
      exact triv.fibre_sub_W_T tz.1 htz.1.1 _ (Jtriv.Φ_proj _ htz.1.2 _ htz.2)
    have hH_vert_eq : ∀ ζ ∈ ball (0 : ℂ) Jtriv.R, H (0, ζ) = centralNormToN setup (ψ ζ) := by
      intro ζ hζ
      apply ν_injective_of_no_nodes setup
      have h1 : ((setup.S.P.geom.norm setup.S.s).ν (ψ ζ)).val = Jtriv.Φ (setup.S.s, ζ) :=
        hψ_eq ζ hζ
      let c : setup.a.val.domain.curve.C :=
        setup.S.iso.hom.symm ((setup.S.P.realise setup.S.s).symm
          ((setup.S.P.geom.norm setup.S.s).ν (ψ ζ)))
      have hc_eq : ((setup.S.P.geom.norm setup.S.s).ν (ψ ζ)).val =
          (setup.S.P.realise setup.S.s (setup.S.iso.hom c)).val := by
        simp [c]
      rw [ν_centralNormToN_of_val setup hc_eq]
      change setup.a.val.domain.curve.ν (triv.π_N (Jtriv.Φ (triv.b₀ 0, ζ))) = c
      rw [triv.b₀_zero, ← h1, hc_eq]
      exact triv.π_N_central c
    letI : IsManifold 𝓘(ℝ, ℂ) ∞ setup.a.val.domain.curve.N := isManifold_real_of_complex
    let φN := extChartAt 𝓘(ℝ, ℂ) z₀
    let f : BaseModel g (n + setup.S.stab.ℓ) × ℂ → ℂ := fun tz => φN (H tz)
    have hf_c1 : ContDiffAt ℝ 1 f (0, 0) := by
      have hH_at : ContMDiffAt (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, ℂ) 1 H (0, 0) := hH_c1.contMDiffAt (hU_open.mem_nhds h00_U)
      have hφ_at : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φN (H (0, 0)) := by
        rw [hH0]
        exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ))).of_le (WithTop.coe_le_coe.mpr le_top)
      have hcomp : ContMDiffAt (𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ)).prod 𝓘(ℝ, ℂ))
          𝓘(ℝ, ℂ) 1 f (0, 0) := hφ_at.comp (0, 0) hH_at
      rw [contMDiffAt_iff] at hcomp
      simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
        extChartAt_prod, extChartAt_model_space_eq_id] using hcomp.2
    let B : ℂ →L[ℝ] ℂ := (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inr ℝ _ ℂ)
    have hB_surj : Function.Surjective B := by
      have hev : (fun ζ => f (0, ζ)) =ᶠ[𝓝 (0 : ℂ)] (fun ζ => φN (centralNormToN setup (ψ ζ))) := by
        filter_upwards [isOpen_ball.mem_nhds (Metric.mem_ball_self Jtriv.R_pos)] with ζ hζ
        simp [f, hH_vert_eq ζ hζ]
      have hB_eq : B = fderiv ℝ (fun ζ => φN (centralNormToN setup (ψ ζ))) 0 := by
        have hcomp : HasFDerivAt (fun ζ : ℂ => f (0, ζ)) B 0 :=
          (hf_c1.differentiableAt (by simp)).hasFDerivAt.comp 0
            (hasFDerivAt_const _ 0 |>.prod (hasFDerivAt_id 0))
        rw [← hcomp.fderiv, hev.fderiv_eq]
      rw [hB_eq]
      have hψ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ 0 :=
        ((contMDiffOn_real_of_complex hψ_hol).contMDiffAt
          (isOpen_ball.mem_nhds (Metric.mem_ball_self Jtriv.R_pos))).mdifferentiableAt (by simp)
      have hcent_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (centralNormToN setup) (ψ 0) :=
        (contMDiff_centralNormToN setup).mdifferentiableAt (by simp)
      have hψ0_eq : centralNormToN setup (ψ 0) = z₀ := by
        rw [← hH_vert_eq 0 (Metric.mem_ball_self Jtriv.R_pos), hH0]
      have hφ_at : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φN (centralNormToN setup (ψ 0)) := by
        rw [hψ0_eq]
        exact (contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := (∞ : WithTop ℕ∞))).mdifferentiableAt (by simp)
      have hfd : fderiv ℝ (fun ζ => φN (centralNormToN setup (ψ ζ))) 0 =
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φN ∘ (centralNormToN setup ∘ ψ)) 0 :=
        (mfderiv_eq_fderiv (f := φN ∘ (centralNormToN setup ∘ ψ)) (x := 0)).symm
      rw [hfd, mfderiv_comp 0 hφ_at (hcent_at.comp 0 hψ_at), mfderiv_comp 0 hcent_at hψ_at]
      have hφ_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φN (centralNormToN setup (ψ 0))) := by
        rw [hψ0_eq]
        have h1 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φN z₀ = ContinuousLinearMap.id ℝ ℂ := by
          rw [mfderiv, if_pos ((contMDiffAt_extChartAt (I := 𝓘(ℝ, ℂ)) (n := (∞ : WithTop ℕ∞))).mdifferentiableAt (by simp))]
          simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ]
          have hev_id : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z₀ φN =ᶠ[𝓝 (φN z₀)] id := by
            filter_upwards [(isOpen_extChartAt_target z₀).mem_nhds (mem_extChartAt_target z₀)] with y hy
            exact φN.right_inv hy
          rw [hev_id.fderiv_eq, fderiv_id]
        rw [h1]; exact Function.surjective_id
      have hcent_surj : Function.Surjective
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (centralNormToN setup) (ψ 0)) := by
        let inv : setup.a.val.domain.curve.N → (setup.S.P.geom.norm setup.S.s).surface.carrier :=
          fun w => setup.S.P.norm setup.S.s (setup.S.iso.lift w)
        have hinv_sm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ inv :=
          contMDiff_real_of_complex_gen
            ((setup.S.P.norm setup.S.s).contMDiff.comp setup.S.iso.lift.contMDiff)
        have hcomp_id : (centralNormToN setup) ∘ inv = id := by
          ext w; simp [centralNormToN, inv]
        have hinv_eq : inv (centralNormToN setup (ψ 0)) = ψ 0 := by
          simp [inv, centralNormToN]
        have h1 := mfderiv_comp (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (I'' := 𝓘(ℝ, ℂ))
          (centralNormToN setup (ψ 0))
          (by rwa [hinv_eq])
          (hinv_sm.mdifferentiableAt (by simp))
        rw [hcomp_id, mfderiv_id] at h1
        intro v
        refine ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) inv (centralNormToN setup (ψ 0)) v, ?_⟩
        have h2 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (centralNormToN setup) (inv (centralNormToN setup (ψ 0)))
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) inv (centralNormToN setup (ψ 0)) v) = v :=
          (DFunLike.congr_fun h1 v).symm
        generalize hq : inv (centralNormToN setup (ψ 0)) = q at h2 hinv_eq
        subst hinv_eq
        exact h2
      exact hφ_surj.comp (hcent_surj.comp (hψ_surj 0 (Metric.mem_ball_self Jtriv.R_pos)))
    let Ψ_map : BaseModel g (n + setup.S.stab.ℓ) × ℂ → BaseModel g (n + setup.S.stab.ℓ) × ℂ :=
      fun tz => (tz.1, f tz)
    have hB_bij : Function.Bijective B.toLinearMap :=
      ⟨(LinearMap.injective_iff_surjective (f := B.toLinearMap)).mpr hB_surj, hB_surj⟩
    let eB : ℂ ≃L[ℝ] ℂ := (LinearEquiv.ofBijective B.toLinearMap hB_bij).toContinuousLinearEquiv
    let A : BaseModel g (n + setup.S.stab.ℓ) →L[ℝ] ℂ :=
      (fderiv ℝ f (0, 0)).comp (ContinuousLinearMap.inl ℝ _ ℂ)
    let L_map : (BaseModel g (n + setup.S.stab.ℓ) × ℂ) →L[ℝ]
        (BaseModel g (n + setup.S.stab.ℓ) × ℂ) :=
      (ContinuousLinearMap.fst ℝ _ ℂ).prod (fderiv ℝ f (0, 0))
    let L_inv : (BaseModel g (n + setup.S.stab.ℓ) × ℂ) →L[ℝ]
        (BaseModel g (n + setup.S.stab.ℓ) × ℂ) :=
      (ContinuousLinearMap.fst ℝ _ ℂ).prod
        (eB.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.snd ℝ _ ℂ - A.comp (ContinuousLinearMap.fst ℝ _ ℂ)))
    have hAB : ∀ tz : BaseModel g (n + setup.S.stab.ℓ) × ℂ,
        fderiv ℝ f (0, 0) tz = A tz.1 + B tz.2 := fun tz => by
      have htz : tz = (tz.1, 0) + (0, tz.2) := by ext <;> simp
      conv_lhs => rw [htz]
      rw [map_add]; rfl
    let eL : (BaseModel g (n + setup.S.stab.ℓ) × ℂ) ≃L[ℝ]
        (BaseModel g (n + setup.S.stab.ℓ) × ℂ) :=
      ContinuousLinearEquiv.equivOfInverse L_map L_inv
        (fun tz => by
          ext
          · simp [L_map, L_inv]
          · change eB.symm (fderiv ℝ f (0, 0) tz - A tz.1) = tz.2
            rw [hAB, add_sub_cancel_left]
            exact eB.symm_apply_apply tz.2)
        (fun ty => by
          ext
          · simp [L_map, L_inv]
          · change fderiv ℝ f (0, 0) (ty.1, eB.symm (ty.2 - A ty.1)) = ty.2
            rw [hAB]
            change A ty.1 + eB (eB.symm (ty.2 - A ty.1)) = ty.2
            rw [eB.apply_symm_apply, add_sub_cancel])
    have hΨ_strict : HasStrictFDerivAt Ψ_map (eL : _ →L[ℝ] _) (0, 0) :=
      (hasStrictFDerivAt_fst).prod (hf_c1.hasStrictFDerivAt (by simp))
    let hinv := hΨ_strict.toPartialHomeomorph Ψ_map
    have h00_src : ((0 : BaseModel g (n + setup.S.stab.ℓ)), (0 : ℂ)) ∈ hinv.source :=
      hΨ_strict.mem_toPartialHomeomorph_source
    have hΨ0 : Ψ_map (0, 0) = (0, φN z₀) := by
      change ((0 : BaseModel g (n + setup.S.stab.ℓ)), φN (H (0, 0))) = (0, φN z₀)
      rw [hH0]
    have h0y_tgt : ((0 : BaseModel g (n + setup.S.stab.ℓ)), φN z₀) ∈ hinv.target :=
      hΨ0 ▸ hinv.map_source h00_src
    have hsymm0 : hinv.symm (0, φN z₀) = (0, 0) := by
      rw [← hΨ0]; exact hinv.left_inv h00_src
    let U_good : Set (BaseModel g (n + setup.S.stab.ℓ) × ℂ) :=
      U_dom ∩ H ⁻¹' φN.source
    have hU_good_open : IsOpen U_good :=
      hH_c1.continuousOn.isOpen_inter_preimage hU_open (isOpen_extChartAt_source z₀)
    have hT_good_open : IsOpen (hinv.target ∩ hinv.symm ⁻¹' U_good) :=
      hinv.continuousOn_symm.isOpen_inter_preimage hinv.open_target hU_good_open
    have h0y_good : ((0 : BaseModel g (n + setup.S.stab.ℓ)), φN z₀) ∈
        hinv.target ∩ hinv.symm ⁻¹' U_good := by
      refine ⟨h0y_tgt, ?_⟩
      show hinv.symm (0, φN z₀) ∈ U_good
      rw [hsymm0]
      exact ⟨h00_U, by show H (0, 0) ∈ φN.source; rw [hH0]; exact mem_extChartAt_source z₀⟩
    obtain ⟨Ω_z, U_y, hΩ_open, hUy_open, h0_Ω, hy_Uy, hprod_sub⟩ :=
      isOpen_prod_iff.mp hT_good_open 0 (φN z₀) h0y_good
    let Ω_z' : Set (BaseModel g (n + setup.S.stab.ℓ)) := Ω_z ∩ triv.Ω_B
    let V_z : Set setup.a.val.domain.curve.N := φN.source ∩ φN ⁻¹' U_y
    refine ⟨Ω_z', V_z, hΩ_open.inter triv.isOpen_Ω_B, ⟨h0_Ω, triv.zero_mem_Ω_B⟩, inter_subset_right,
      (continuousOn_extChartAt z₀).isOpen_inter_preimage (isOpen_extChartAt_source z₀) hUy_open,
      ⟨mem_extChartAt_source z₀, hy_Uy⟩, fun t ht z hz => ?_⟩
    have hT := hprod_sub (mk_mem_prod ht.1 hz.2)
    let tz := hinv.symm (t, φN z)
    have htz_good : tz ∈ U_good := hT.2
    have hΨ_eq : Ψ_map tz = (t, φN z) := hinv.right_inv hT.1
    have htz1 : tz.1 = t := congrArg Prod.fst hΨ_eq
    have htz2 : φN (H tz) = φN z := congrArg Prod.snd hΨ_eq
    have hH_eq : H tz = z := φN.injOn htz_good.2 hz.1 htz2
    refine ⟨⟨Jtriv.Φ (triv.b₀ t, tz.2), ?_⟩, ?_⟩
    · exact Jtriv.Φ_proj _ (htz1 ▸ htz_good.1.1.2) _ htz_good.1.2
    · change triv.π_N (Jtriv.Φ (triv.b₀ t, tz.2)) = z
      rw [← htz1]; exact hH_eq
  choose Ω_z V_z hΩ_open h0_Ω hΩ_sub hV_open hz_V hsurj using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V_z hV_open
    (fun z _ => mem_iUnion.mpr ⟨z, hz_V z⟩)
  let Ω_surj : Set (BaseModel g (n + setup.S.stab.ℓ)) :=
    triv.Ω_B ∩ ⋂ z ∈ s, Ω_z z
  refine ⟨Ω_surj, triv.isOpen_Ω_B.inter (isOpen_biInter_finset fun z _ => hΩ_open z),
    ⟨triv.zero_mem_Ω_B, mem_iInter₂.mpr fun z _ => h0_Ω z⟩, inter_subset_left, fun t ht z => ?_⟩
  have hz_cov : z ∈ ⋃ z₀ ∈ s, V_z z₀ := hs (mem_univ z)
  obtain ⟨z₀, hz₀_s, hz_Vz⟩ := mem_iUnion₂.mp hz_cov
  exact hsurj z₀ t (mem_iInter₂.mp ht.2 z₀ hz₀_s) z hz_Vz

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
