import ImplicitAtlas.Impl.Full.GW.PerturbationExtension.LocalForm

/-!
# Smoothness of cut-off `(0,1)`-projected local vertical forms (Pardon Lemma 9.2.9)

Abstracts the raw chart-pushed linear map `ω_raw` so that `AN.IsSmoothVerticalForm` of the
cut-off `(0,1)`-projection compiles instantaneously without unfolding `mfderiv` or `localFormVec`.
-/

set_option maxHeartbeats 800000
noncomputable section
open scoped Manifold ContDiff Topology Bundle
open Set Filter Topology

namespace ImplicitAtlas.Impl.Full.GW.PerturbationExtension

open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Build

variable {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {J : TameJ W} {g n r : ℕ}

/-- Given a smooth raw linear map `ω_raw` on `W_C0 × U_X` and smooth cutoffs `χ_C`, `χ_X`
supported inside `W_C ⊆ W_C0 ∩ F.regular` and `U_X`, the cut-off `(j, J)`-antilinear projection
satisfies `AN.IsSmoothVerticalForm`. -/
theorem isSmoothVerticalForm_projected_cutoff
    {F : ThickeningFamily g n r}
    {W_C0 W_C : Set F.C} {U_X : Set X}
    (hW_open : IsOpen W_C) (hU_open : IsOpen U_X)
    (hW_sub_W0 : W_C ⊆ W_C0) (hW_sub_reg : W_C ⊆ F.regular)
    {χ_C : F.C → ℝ} {χ_X : X → ℝ}
    (hχC_sm : ContMDiff 𝓘(ℝ, TotalModel g (n + r)) 𝓘(ℝ, ℝ) ∞ χ_C)
    (hχX_sm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℝ) ∞ χ_X)
    (hχC_supp : tsupport χ_C ⊆ W_C) (hχX_supp : tsupport χ_X ⊆ U_X)
    (ω_raw : ∀ c : F.C, ∀ x : X,
      TangentSpace 𝓘(ℝ, TotalModel g (n + r)) c →ₗ[ℝ] TangentSpace 𝓘(ℝ, V) x)
    (hraw : letI := F.geom.total; letI := J.ac.manifold;
      ContMDiffOn (𝓘(ℝ, TotalModel g (n + r)).tangent.prod 𝓘(ℝ, V)) 𝓘(ℝ, V).tangent ∞
        (fun q : TangentBundle 𝓘(ℝ, TotalModel g (n + r)) F.C × X =>
          (⟨q.2, ω_raw q.1.1 q.2 q.1.2⟩ : TangentBundle 𝓘(ℝ, V) X))
        {q | q.1.1 ∈ W_C0 ∧ q.2 ∈ U_X}) :
    let IB := 𝓘(ℝ, BaseModel g (n + r))
    let IC := 𝓘(ℝ, TotalModel g (n + r))
    let IX := 𝓘(ℝ, V)
    letI := F.geom.total
    letI := J.ac.manifold
    let form : AN.VerticalForms F.F IB IC IX 0 X := fun p x =>
      ((1 / 2 : ℝ) * χ_X x) •
        ((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype +
          (J.ac.endo x).toLinearMap.comp
            (((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype).comp
              (F.geom.j p.val.2 p.property.1)))
    AN.IsSmoothVerticalForm (fun p x => (χ_C p.val.2) • form p x) := by
  classical
  let IB := 𝓘(ℝ, BaseModel g (n + r))
  let IC := 𝓘(ℝ, TotalModel g (n + r))
  let IX := 𝓘(ℝ, V)
  letI : IsManifold IC ∞ F.C := F.geom.total
  letI : IsManifold IX ∞ X := J.ac.manifold
  let form : AN.VerticalForms F.F IB IC IX 0 X := fun p x =>
    ((1 / 2 : ℝ) * χ_X x) •
      ((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype +
        (J.ac.endo x).toLinearMap.comp
          (((ω_raw p.val.2 x).comp (F.vertical p.val.2).subtype).comp
            (F.geom.j p.val.2 p.property.1)))
  have hform_zero_X : ∀ p x, χ_X x = 0 → form p x = 0 := fun p x hx => by
    dsimp only [form]; rw [hx, mul_zero, zero_smul]
  let M_amb := (Fin 0 → F.C) × TangentBundle IC F.C × X
  let IM_amb := (ModelWithCorners.pi (fun _ : Fin 0 => IC)).prod (IC.tangent.prod IX)
  let S_dom : Set M_amb :=
    {p | F.F.InFibreProduct IB IC p.1 p.2.1.proj ∧ p.2.1.snd ∈ F.vertical p.2.1.proj}
  let g_fn : M_amb → TangentBundle IX X := fun p =>
    if h : p.2.1.proj ∈ W_C ∧ p.2.2 ∈ U_X ∧ p.2.1.snd ∈ F.vertical p.2.1.proj then
      ⟨p.2.2, χ_C p.2.1.proj • form (F.atRegular p.2.1.proj (hW_sub_reg h.1)) p.2.2
        ⟨p.2.1.snd, h.2.2⟩⟩
    else ⟨p.2.2, 0⟩
  refine ⟨g_fn, ?_, fun t c h x v => ?_⟩
  · obtain ⟨g_j, hgj_sm, hgj_eq⟩ := F.geom.smooth_j
    have hbase_X : ContMDiff IM_amb IX ∞ (fun p : M_amb => p.2.2) :=
      contMDiff_snd.comp contMDiff_snd
    have hproj_C : ContMDiff IM_amb IC ∞ (fun p : M_amb => p.2.1.proj) :=
      (Bundle.contMDiff_proj (TangentSpace IC)).comp (contMDiff_fst.comp contMDiff_snd)
    intro p₀ hp₀
    by_cases hc₀_s : p₀.2.1.proj ∈ tsupport χ_C
    · by_cases hx₀_s : p₀.2.2 ∈ tsupport χ_X
      · let O : Set M_amb := {p | p.2.1.proj ∈ W_C ∧ p.2.2 ∈ U_X}
        have hO_open : IsOpen O :=
          (hW_open.preimage hproj_C.continuous).inter (hU_open.preimage hbase_X.continuous)
        have hp₀_O : p₀ ∈ O := ⟨hχC_supp hc₀_s, hχX_supp hx₀_s⟩
        have hT1 : ContMDiffOn IM_amb IX.tangent ∞
            (fun p : M_amb => (⟨p.2.2, ω_raw p.2.1.proj p.2.2 p.2.1.snd⟩ : TangentBundle IX X))
            (S_dom ∩ O) :=
          hraw.comp contMDiff_snd.contMDiffOn fun p hp => ⟨hW_sub_W0 hp.2.1, hp.2.2⟩
        have hgj_on : ContMDiffOn IM_amb IC.tangent ∞
            (fun p : M_amb => g_j p.2.1) (S_dom ∩ O) :=
          hgj_sm.comp (contMDiff_fst.comp contMDiff_snd).contMDiffOn
            fun p hp => ⟨hp.1.1.1, hp.1.2⟩
        have hT2_pre : ContMDiffOn IM_amb IX.tangent ∞
            (fun p : M_amb => (⟨p.2.2, ω_raw (g_j p.2.1).proj p.2.2 (g_j p.2.1).snd⟩ :
              TangentBundle IX X)) (S_dom ∩ O) :=
          hraw.comp (hgj_on.prod_mk hbase_X.contMDiffOn) fun p hp => by
            have hgj_p : g_j p.2.1 =
                ⟨p.2.1.proj, (F.geom.j p.2.1.proj hp.1.1.1 ⟨p.2.1.snd, hp.1.2⟩).val⟩ :=
              hgj_eq p.2.1.proj hp.1.1.1 ⟨p.2.1.snd, hp.1.2⟩
            change (g_j p.2.1).proj ∈ W_C0 ∧ p.2.2 ∈ U_X
            rw [hgj_p]; exact ⟨hW_sub_W0 hp.2.1, hp.2.2⟩
        have hT2 : ContMDiffOn IM_amb IX.tangent ∞
            (fun p : M_amb => (⟨p.2.2, J.ac.endo p.2.2 (ω_raw (g_j p.2.1).proj p.2.2
              (g_j p.2.1).snd)⟩ : TangentBundle IX X)) (S_dom ∩ O) :=
          J.smooth.comp_contMDiffOn hT2_pre
        have hscal : ContMDiffOn IM_amb 𝓘(ℝ, ℝ) ∞
            (fun p : M_amb => χ_C p.2.1.proj * ((1 / 2 : ℝ) * χ_X p.2.2)) (S_dom ∩ O) :=
          (hχC_sm.comp hproj_C).contMDiffOn.mul
            (contMDiffOn_const.mul (hχX_sm.comp hbase_X).contMDiffOn)
        have hcomb := contMDiffOn_tangent_smul hscal (contMDiffOn_tangent_add hT1 hT2)
        have hg_on : ContMDiffOn IM_amb IX.tangent ∞ g_fn (S_dom ∩ O) := by
          refine hcomb.congr fun p hp => ?_
          have hcond : p.2.1.proj ∈ W_C ∧ p.2.2 ∈ U_X ∧ p.2.1.snd ∈ F.vertical p.2.1.proj :=
            ⟨hp.2.1, hp.2.2, hp.1.2⟩
          have hgj_p : g_j p.2.1 =
              ⟨p.2.1.proj, (F.geom.j p.2.1.proj (hW_sub_reg hp.2.1) ⟨p.2.1.snd, hp.1.2⟩).val⟩ :=
            hgj_eq p.2.1.proj (hW_sub_reg hp.2.1) ⟨p.2.1.snd, hp.1.2⟩
          dsimp only [g_fn]
          rw [dif_pos hcond]
          refine congrArg (Bundle.TotalSpace.mk p.2.2) ?_
          rw [hgj_p]
          exact (mul_smul (χ_C p.2.1.proj) ((1 / 2 : ℝ) * χ_X p.2.2) _).symm
        exact (hg_on p₀ ⟨hp₀, hp₀_O⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hp₀_O)))
      · let O : Set M_amb := {p | p.2.2 ∉ tsupport χ_X}
        have hO_open : IsOpen O := (isClosed_tsupport χ_X).isOpen_compl.preimage hbase_X.continuous
        have hg_on : ContMDiffOn IM_amb IX.tangent ∞ g_fn (S_dom ∩ O) := by
          refine (contMDiffOn_tangent_zero hbase_X.contMDiffOn).congr fun p hp => ?_
          have hχ0 : χ_X p.2.2 = 0 := image_eq_zero_of_nmem_tsupport hp.2
          dsimp only [g_fn]
          by_cases hc : p.2.1.proj ∈ W_C ∧ p.2.2 ∈ U_X ∧ p.2.1.snd ∈ F.vertical p.2.1.proj
          · rw [dif_pos hc]
            refine congrArg (Bundle.TotalSpace.mk p.2.2) ?_
            rw [hform_zero_X _ _ hχ0, LinearMap.zero_apply, smul_zero]
          · rw [dif_neg hc]
        exact (hg_on p₀ ⟨hp₀, hx₀_s⟩).mono_of_mem_nhdsWithin
          (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hx₀_s)))
    · let O : Set M_amb := {p | p.2.1.proj ∉ tsupport χ_C}
      have hO_open : IsOpen O := (isClosed_tsupport χ_C).isOpen_compl.preimage hproj_C.continuous
      have hg_on : ContMDiffOn IM_amb IX.tangent ∞ g_fn (S_dom ∩ O) := by
        refine (contMDiffOn_tangent_zero hbase_X.contMDiffOn).congr fun p hp => ?_
        have hχ0 : χ_C p.2.1.proj = 0 := image_eq_zero_of_nmem_tsupport hp.2
        dsimp only [g_fn]
        by_cases hc : p.2.1.proj ∈ W_C ∧ p.2.2 ∈ U_X ∧ p.2.1.snd ∈ F.vertical p.2.1.proj
        · rw [dif_pos hc]
          refine congrArg (Bundle.TotalSpace.mk p.2.2) ?_
          rw [hχ0, zero_smul]
        · rw [dif_neg hc]
      exact (hg_on p₀ ⟨hp₀, hc₀_s⟩).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hO_open.mem_nhds hc₀_s)))
  · dsimp only [g_fn]
    by_cases hc : c ∈ W_C ∧ x ∈ U_X ∧ v.val ∈ F.vertical c
    · rw [dif_pos hc]; rfl
    · rw [dif_neg hc]
      refine congrArg (Bundle.TotalSpace.mk x) ?_
      by_cases h1 : c ∈ W_C
      · have hx_not : x ∉ U_X := fun hx => hc ⟨h1, hx, v.property⟩
        have hχ0 : χ_X x = 0 := image_eq_zero_of_nmem_tsupport fun hs => hx_not (hχX_supp hs)
        rw [LinearMap.smul_apply, hχ0, mul_zero, zero_smul, LinearMap.zero_apply, smul_zero]
      · have hχ0 : χ_C c = 0 := image_eq_zero_of_nmem_tsupport fun hs => h1 (hχC_supp hs)
        rw [LinearMap.smul_apply, hχ0, zero_smul]

end ImplicitAtlas.Impl.Full.GW.PerturbationExtension
