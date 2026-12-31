import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare

/-!
# Smoothness of Local Fibre Trivializations and Patch Pullbacks

1. `LocalFibreTriv.Φ_contMDiffOn_real`: joint `C^∞` smoothness of a local fibre trivialization
   `Φ : Q.B × ℂ → Q.T` on `U_B ×ˢ ball 0 R`.
2. `PatchData.u_symm_mem_regular`: points in `triv.W_T ∩ pd.u.target` pull back to regular points
   of `(α i).family`.
3. `PatchData.u_symm_Φ_deriv_vertical`: fibre derivatives along `z ↦ pd.u.symm (triv.Φ (b, z))`
   are vertical in `(α i).family`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.LocalTrivSmooth

/-- Joint real-smoothness of `triv.Φ : Q.B × ℂ → Q.T` on `triv.U_B ×ˢ ball 0 triv.R`. -/
lemma LocalFibreTriv.Φ_contMDiffOn_real {g k : ℕ} {Q : CurvePatch g k} {b₀ : Q.B} {p : Q.T}
    (triv : LocalFibreTriv Q b₀ p) :
    ContMDiffOn (𝓘(ℝ, BaseModel g k).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g k) ∞
      triv.Φ (triv.U_B ×ˢ ball (0 : ℂ) triv.R) := by
  intro ⟨b, z⟩ ⟨hb, hz⟩
  have hw_WT : triv.Φ (b, z) ∈ triv.W_T := triv.Φ_mem b hb z hz
  let w : Q.T := triv.Φ (b, z)
  let φB := extChartAt 𝓘(ℂ, BaseModel g k) b
  let φT := extChartAt 𝓘(ℂ, TotalModel g k) w
  let H : TotalModel g k → BaseModel g k × ℂ :=
    fun x => (φB (Q.F.proj (φT.symm x)), triv.coord (φT.symm x))
  have hproj_at : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, BaseModel g k) ω Q.F.proj w :=
    Q.hol.contMDiffAt
  have hcoord_at : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω triv.coord w :=
    triv.coord_hol.contMDiffAt (triv.W_T_open.mem_nhds hw_WT)
  have hH_cd : ContDiffAt ℂ ω H (φT w) := by
    have h1 : ContDiffAt ℂ ω (fun x => φB (Q.F.proj (φT.symm x))) (φT w) := by
      have h := (contMDiffAt_iff.mp hproj_at).2
      simpa [writtenInExtChartAt, φB, φT, w, triv.Φ_proj b hb z hz,
        modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h
    have h2 : ContDiffAt ℂ ω (fun x => triv.coord (φT.symm x)) (φT w) := by
      have h := (contMDiffAt_iff.mp hcoord_at).2
      simpa [writtenInExtChartAt, φT, w, modelWithCornersSelf_coe, range_id,
        contDiffWithinAt_univ, extChartAt_model_space_eq_id] using h
    exact h1.prod h2
  have hH_diff : DifferentiableAt ℂ H (φT w) := hH_cd.differentiableAt (by simp)
  -- Surjectivity of fderiv ℂ H (φT w)
  have hH_surj : Function.Surjective (fderiv ℂ H (φT w)) := by
    have hπ_cd : ContDiffAt ℂ ω (fun x => φB (Q.F.proj (φT.symm x))) (φT w) := by
      have h := (contMDiffAt_iff.mp hproj_at).2
      simpa [writtenInExtChartAt, φB, φT, w, triv.Φ_proj b hb z hz,
        modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h
    have hπ_diff : DifferentiableAt ℂ (fun x => φB (Q.F.proj (φT.symm x))) (φT w) :=
      hπ_cd.differentiableAt (by simp)
    have hπ_surj : Function.Surjective (fderiv ℂ (fun x => φB (Q.F.proj (φT.symm x))) (φT w)) := by
      have hmd : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj w :=
        Q.geom.projection.mdifferentiableAt (by simp)
      have hmf : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj w =
          fderiv ℝ (fun x => φB (Q.F.proj (φT.symm x))) (φT w) := by
        rw [mfderiv, if_pos hmd]
        simp only [writtenInExtChartAt, φB, φT, w, triv.Φ_proj b hb z hz,
          modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id, fderivWithin_univ,
          Function.comp_def]
        rfl
      have hres : ∀ v, fderiv ℝ (fun x => φB (Q.F.proj (φT.symm x))) (φT w) v =
          fderiv ℂ (fun x => φB (Q.F.proj (φT.symm x))) (φT w) v := fun v =>
        congrArg (fun L : TotalModel g k →L[ℝ] BaseModel g k => L v)
          (hπ_diff.hasFDerivAt.restrictScalars ℝ).fderiv
      intro u
      obtain ⟨v, hv⟩ := triv.W_T_smooth hw_WT u
      exact ⟨v, by rw [← hres v, ← hmf]; exact hv⟩
    -- Vertical tangent vector from z ↦ Φ(b, z)
    have hΦz_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g k) ω (fun ζ => triv.Φ (b, ζ)) z :=
      (triv.Φ_hol b hb).contMDiffAt (isOpen_ball.mem_nhds hz)
    have hΦz_cd : ContDiffAt ℂ ω (fun ζ => φT (triv.Φ (b, ζ))) z := by
      have h := (contMDiffAt_iff.mp hΦz_at).2
      simpa [writtenInExtChartAt, φT, w, modelWithCornersSelf_coe, range_id,
        contDiffWithinAt_univ, extChartAt_model_space_eq_id] using h
    have hΦz_diff : DifferentiableAt ℂ (fun ζ => φT (triv.Φ (b, ζ))) z :=
      hΦz_cd.differentiableAt (by simp)
    have hcomp_ev : (H ∘ fun ζ => φT (triv.Φ (b, ζ))) =ᶠ[𝓝 z] (fun ζ => (φB b, ζ)) := by
      have hopen : IsOpen ((ball (0 : ℂ) triv.R) ∩ (fun ζ => triv.Φ (b, ζ)) ⁻¹' φT.source) :=
        ((triv.Φ_hol b hb).continuousOn).isOpen_inter_preimage isOpen_ball
          (isOpen_extChartAt_source (I := 𝓘(ℂ, TotalModel g k)) w)
      refine Filter.eventually_of_mem
        (hopen.mem_nhds ⟨hz, mem_extChartAt_source (I := 𝓘(ℂ, TotalModel g k)) w⟩) ?_
      intro ζ ⟨hζ_ball, hζ_src⟩
      simp only [Function.comp_apply, H]
      rw [φT.left_inv hζ_src, triv.Φ_proj b hb ζ hζ_ball, triv.coord_Φ b hb ζ hζ_ball]
    have hcomp_fd := ((hH_diff.hasFDerivAt.comp z hΦz_diff.hasFDerivAt).congr_of_eventuallyEq
      hcomp_ev.symm).fderiv
    have hconst_id : fderiv ℂ (fun ζ : ℂ => (φB b, ζ)) z (1 : ℂ) = ((0 : BaseModel g k), (1 : ℂ)) := by
      have h1 : HasFDerivAt (fun ζ : ℂ => (φB b, ζ))
          ((0 : ℂ →L[ℂ] BaseModel g k).prod (ContinuousLinearMap.id ℂ ℂ)) z :=
        (hasFDerivAt_const (φB b) z).prod (hasFDerivAt_id z)
      simpa using congrArg (fun L : ℂ →L[ℂ] BaseModel g k × ℂ => L 1) h1.fderiv
    let v_z : TotalModel g k := fderiv ℂ (fun ζ => φT (triv.Φ (b, ζ))) z 1
    have hvz_img : fderiv ℂ H (φT w) v_z = (0, 1) := by
      have h1 := congrArg (fun L : ℂ →L[ℂ] BaseModel g k × ℂ => L 1) hcomp_fd
      dsimp only at h1
      rw [hconst_id] at h1
      exact h1.symm
    have hfst : ∀ v, (fderiv ℂ H (φT w) v).1 =
        fderiv ℂ (fun x => φB (Q.F.proj (φT.symm x))) (φT w) v := fun v => by
      have h2 := ((hasFDerivAt_fst (𝕜 := ℂ)).comp (φT w) hH_diff.hasFDerivAt).fderiv
      exact (congrArg (fun L : TotalModel g k →L[ℂ] BaseModel g k => L v) h2).symm
    intro ⟨u, t⟩
    obtain ⟨v₁, hv₁⟩ := hπ_surj u
    refine ⟨v₁ + (t - (fderiv ℂ H (φT w) v₁).2) • v_z, ?_⟩
    rw [map_add, map_smul, hvz_img]
    ext
    · simp [hfst, hv₁]
    · simp
  have hdim : Module.finrank ℂ (TotalModel g k) = Module.finrank ℂ (BaseModel g k × ℂ) := by
    simp [BaseModel, TotalModel, Module.finrank_prod, Module.finrank_fin_fun]
  have hH_bij : Function.Bijective (fderiv ℂ H (φT w) : TotalModel g k →ₗ[ℂ] BaseModel g k × ℂ) :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hH_surj, hH_surj⟩
  let eH : TotalModel g k ≃L[ℂ] BaseModel g k × ℂ :=
    (LinearEquiv.ofBijective (fderiv ℂ H (φT w) : TotalModel g k →ₗ[ℂ] BaseModel g k × ℂ)
      hH_bij).toContinuousLinearEquiv
  have hH_strict : HasStrictFDerivAt H (eH : TotalModel g k →L[ℂ] BaseModel g k × ℂ) (φT w) :=
    hH_cd.hasStrictFDerivAt (by simp)
  let Φ_inv := hH_cd.localInverse (f' := eH) hH_strict.hasFDerivAt (by simp)
  have hΦ_loc_inv : ContDiffAt ℂ ω Φ_inv (φB b, z) := by
    have hHw : H (φT w) = (φB b, z) := by
      simp [H, φT.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, TotalModel g k)) w), w,
        triv.Φ_proj b hb z hz, triv.coord_Φ b hb z hz]
    rw [← hHw]
    exact hH_cd.to_localInverse hH_strict.hasFDerivAt (by simp)
  have hΦ_cont_at : ContinuousAt triv.Φ (b, z) :=
    triv.Φ_cont.continuousAt ((triv.U_B_open.prod isOpen_ball).mem_nhds ⟨hb, hz⟩)
  have hΦ_written_ev :
      (fun q : BaseModel g k × ℂ => φT (triv.Φ (φB.symm q.1, q.2))) =ᶠ[𝓝 (φB b, z)] Φ_inv := by
    have hcont_chart : ContinuousAt (fun q : BaseModel g k × ℂ => (φB.symm q.1, q.2)) (φB b, z) :=
      ((continuousAt_extChartAt_symm (I := 𝓘(ℂ, BaseModel g k)) b).comp_of_eq
        continuousAt_fst rfl).prod continuousAt_snd
    have hcont_Φchart : ContinuousAt (fun q : BaseModel g k × ℂ => triv.Φ (φB.symm q.1, q.2)) (φB b, z) := by
      refine hΦ_cont_at.comp_of_eq hcont_chart ?_
      simp [φB.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, BaseModel g k)) b)]
    have hcont_φTΦ : ContinuousAt (fun q : BaseModel g k × ℂ => φT (triv.Φ (φB.symm q.1, q.2))) (φB b, z) := by
      refine (continuousAt_extChartAt (I := 𝓘(ℂ, TotalModel g k)) w).comp_of_eq hcont_Φchart ?_
      simp [φB.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, BaseModel g k)) b), w]
    have hleft_inv_ev : ∀ᶠ q in 𝓝 (φB b, z),
        Φ_inv (H (φT (triv.Φ (φB.symm q.1, q.2)))) = φT (triv.Φ (φB.symm q.1, q.2)) := by
      have hval : (fun q : BaseModel g k × ℂ => φT (triv.Φ (φB.symm q.1, q.2))) (φB b, z) = φT w := by
        simp [φB.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, BaseModel g k)) b), w]
      exact hcont_φTΦ.eventually (by rw [hval]; exact hH_strict.eventually_left_inverse)
    have hp1 : ∀ᶠ q : BaseModel g k × ℂ in 𝓝 (φB b, z), q.1 ∈ φB.target :=
      continuousAt_fst.preimage_mem_nhds (extChartAt_target_mem_nhds (I := 𝓘(ℂ, BaseModel g k)) b)
    have hp2 : ∀ᶠ q : BaseModel g k × ℂ in 𝓝 (φB b, z), φB.symm q.1 ∈ triv.U_B ∧ q.2 ∈ ball (0 : ℂ) triv.R :=
      hcont_chart.eventually (p := fun y : Q.B × ℂ => y.1 ∈ triv.U_B ∧ y.2 ∈ ball (0 : ℂ) triv.R) (by
        dsimp only
        rw [φB.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, BaseModel g k)) b)]
        exact (triv.U_B_open.prod isOpen_ball).mem_nhds ⟨hb, hz⟩)
    have hp3 : ∀ᶠ q : BaseModel g k × ℂ in 𝓝 (φB b, z), triv.Φ (φB.symm q.1, q.2) ∈ φT.source :=
      hcont_Φchart.eventually (p := fun y : Q.T => y ∈ φT.source) (by
        dsimp only
        rw [φB.left_inv (mem_extChartAt_source (I := 𝓘(ℂ, BaseModel g k)) b)]
        exact (isOpen_extChartAt_source (I := 𝓘(ℂ, TotalModel g k)) w).mem_nhds
          (mem_extChartAt_source (I := 𝓘(ℂ, TotalModel g k)) w))
    filter_upwards [hp1, hp2, hp3, hleft_inv_ev] with q hq1 ⟨hq2, hq3⟩ hq4 hq5
    have hHq : H (φT (triv.Φ (φB.symm q.1, q.2))) = q := by
      ext
      · simp only [H]
        rw [φT.left_inv hq4, triv.Φ_proj _ hq2 _ hq3, φB.right_inv hq1]
      · simp only [H]
        rw [φT.left_inv hq4, triv.coord_Φ _ hq2 _ hq3]
    rw [← hq5, hHq]
  have hcd_real : ContDiffAt ℝ ∞
      (fun q : BaseModel g k × ℂ => φT (triv.Φ (φB.symm q.1, q.2))) (φB b, z) :=
    ((hΦ_loc_inv.congr_of_eventuallyEq hΦ_written_ev).of_le (by simp)).restrict_scalars ℝ
  exact (contMDiffAt_iff.mpr ⟨hΦ_cont_at, by
    simpa [writtenInExtChartAt, φB, φT, w, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ, extChartAt_model_space_eq_id] using hcd_real.contDiffWithinAt⟩).contMDiffWithinAt

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- For `q ∈ triv.W_T ∩ pd.u.target`, `pd.u.symm q` lies in `(α i).family.regular`. -/
lemma PatchData.u_symm_mem_regular {a : StableThickened J β α} {i : ι} (pd : PatchData α a i)
    {p_i : pd.Q.T} (triv : LocalFibreTriv pd.Q pd.b₀ p_i)
    {q : pd.Q.T} (hq_WT : q ∈ triv.W_T) (hq_tgt : q ∈ pd.u.target) :
    pd.u.symm q ∈ (α i).family.regular := by
  let pt := pd.u.symm q
  have hpt_src : pt ∈ pd.u.source := pd.u.map_target hq_tgt
  have hm_src : (α i).family.F.proj pt ∈ pd.f.source := by rwa [pd.hu_src] at hpt_src
  have hq_eq : pd.u pt = q := pd.u.right_inv hq_tgt
  have hproj_eq : pd.Q.F.proj q = pd.f ((α i).family.F.proj pt) := by
    rw [← hq_eq]; exact pd.hproj hpt_src
  let IB := 𝓘(ℝ, BaseModel g (n + (α i).r))
  let IT := 𝓘(ℝ, TotalModel g (n + (α i).r))
  have hmd_f : MDifferentiableAt IB IB pd.f ((α i).family.F.proj pt) :=
    (pd.hf_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (pd.f.open_source.mem_nhds hm_src)
  have hmd_fs : MDifferentiableAt IB IB pd.f.symm (pd.Q.F.proj q) :=
    (pd.hf_symm_smooth.mdifferentiableOn (by simp)).mdifferentiableAt
      (pd.f.open_target.mem_nhds (by rw [hproj_eq]; exact pd.f.map_source hm_src))
  have hmd_us : MDifferentiableAt IT IT pd.u.symm q :=
    (pd.hu_symm_smooth.mdifferentiableOn (by simp)).mdifferentiableAt (pd.u.open_target.mem_nhds hq_tgt)
  have hmd_pQ : MDifferentiableAt IT IB pd.Q.F.proj q :=
    pd.Q.geom.projection.mdifferentiableAt (by simp)
  have hmd_pF : MDifferentiableAt IT IB (α i).family.F.proj pt :=
    (α i).family.geom.projection.mdifferentiableAt (by simp)
  have hev : ((α i).family.F.proj ∘ pd.u.symm) =ᶠ[𝓝 q] (pd.f.symm ∘ pd.Q.F.proj) := by
    refine Filter.eventually_of_mem (pd.u.open_target.mem_nhds hq_tgt) fun x hx => ?_
    simp only [Function.comp_apply]
    have hx_src : pd.u.symm x ∈ pd.u.source := pd.u.map_target hx
    have h1 := pd.hproj hx_src
    rw [pd.u.right_inv hx] at h1
    rw [h1, pd.f.left_inv (by rwa [pd.hu_src] at hx_src)]
  have hfd_raw := hev.mfderiv_eq (I := IT) (I' := IB)
  have hfd_l := mfderiv_comp q hmd_pF hmd_us
  have hfd_r := mfderiv_comp q hmd_fs hmd_pQ
  have hfd : (mfderiv IT IB (α i).family.F.proj pt).comp (mfderiv IT IT pd.u.symm q) =
      (mfderiv IB IB pd.f.symm (pd.Q.F.proj q)).comp (mfderiv IT IB pd.Q.F.proj q) :=
    hfd_l.symm.trans (hfd_raw.trans hfd_r)
  have hfs_surj : Function.Surjective (mfderiv IB IB pd.f.symm (pd.Q.F.proj q)) := by
    have hev_f : (pd.f.symm ∘ pd.f) =ᶠ[𝓝 ((α i).family.F.proj pt)] id :=
      Filter.eventually_of_mem (pd.f.open_source.mem_nhds hm_src) (fun x hx => pd.f.left_inv hx)
    have h1 := hev_f.mfderiv_eq (I := IB) (I' := IB)
    have hmd_fs' : MDifferentiableAt IB IB pd.f.symm (pd.f ((α i).family.F.proj pt)) := by
      rw [← hproj_eq]; exact hmd_fs
    rw [mfderiv_id, mfderiv_comp ((α i).family.F.proj pt) hmd_fs' hmd_f] at h1
    intro w
    refine ⟨mfderiv IB IB pd.f ((α i).family.F.proj pt) w, ?_⟩
    have h2 := congrArg (fun L : TangentSpace IB ((α i).family.F.proj pt) →L[ℝ] _ => L w) h1
    rw [hproj_eq]
    simpa using h2
  intro w
  obtain ⟨u₁, hu₁⟩ := hfs_surj w
  obtain ⟨v₁, hv₁⟩ := triv.W_T_smooth hq_WT u₁
  refine ⟨mfderiv IT IT pd.u.symm q v₁, ?_⟩
  have h2 := congrArg (fun L : TangentSpace IT q →L[ℝ] _ => L v₁) hfd
  dsimp only [ContinuousLinearMap.comp_apply] at h2
  exact h2.trans (by
    change mfderiv IB IB pd.f.symm (pd.Q.F.proj q) (mfderiv IT IB pd.Q.F.proj q v₁) = w
    rw [hv₁, hu₁])

/-- The derivative along `z ↦ pd.u.symm (triv.Φ (b, z))` is vertical in `(α i).family`. -/
lemma PatchData.u_symm_Φ_deriv_vertical {a : StableThickened J β α} {i : ι} (pd : PatchData α a i)
    {p_i : pd.Q.T} (triv : LocalFibreTriv pd.Q pd.b₀ p_i)
    {b : pd.Q.B} (hb_U : b ∈ triv.U_B) (hb_tgt : b ∈ pd.f.target)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) triv.R) (dw : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g (n + (α i).r))
        (fun z => pd.u.symm (triv.Φ (b, z))) w dw ∈
      (α i).family.vertical (pd.u.symm (triv.Φ (b, w))) := by
  let IB := 𝓘(ℝ, BaseModel g (n + (α i).r))
  let IT := 𝓘(ℝ, TotalModel g (n + (α i).r))
  have hev : ((α i).family.F.proj ∘ fun z => pd.u.symm (triv.Φ (b, z))) =ᶠ[𝓝 w]
      (fun _ : ℂ => pd.f.symm b) := by
    refine Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun z hz => ?_
    simp only [Function.comp_apply]
    have hqtgt : triv.Φ (b, z) ∈ pd.u.target := by
      rw [pd.hu_tgt, mem_preimage, triv.Φ_proj b hb_U z hz]; exact hb_tgt
    have hpsrc : pd.u.symm (triv.Φ (b, z)) ∈ pd.u.source := pd.u.map_target hqtgt
    have h1 := pd.hproj hpsrc
    rw [pd.u.right_inv hqtgt, triv.Φ_proj b hb_U z hz] at h1
    have h2 := congrArg pd.f.symm h1
    rw [pd.f.left_inv (by rwa [pd.hu_src] at hpsrc)] at h2
    exact h2.symm
  have hΦ_real : ContMDiffAt 𝓘(ℝ, ℂ) IT ∞ (fun z => triv.Φ (b, z)) w :=
    ((LocalFibreTriv.Φ_contMDiffOn_real triv).comp (contMDiffOn_const.prod_mk contMDiffOn_id)
      (fun z hz => ⟨hb_U, hz⟩)).contMDiffAt (isOpen_ball.mem_nhds hw)
  have hqtgt_w : triv.Φ (b, w) ∈ pd.u.target := by
    rw [pd.hu_tgt, mem_preimage, triv.Φ_proj b hb_U w hw]; exact hb_tgt
  have hmd_us : MDifferentiableAt IT IT pd.u.symm (triv.Φ (b, w)) :=
    (pd.hu_symm_smooth.mdifferentiableOn (by simp)).mdifferentiableAt
      (pd.u.open_target.mem_nhds hqtgt_w)
  have hmd_comp : MDifferentiableAt 𝓘(ℝ, ℂ) IT (fun z => pd.u.symm (triv.Φ (b, z))) w :=
    hmd_us.comp w (hΦ_real.mdifferentiableAt (by simp))
  have hmd_pF : MDifferentiableAt IT IB (α i).family.F.proj (pd.u.symm (triv.Φ (b, w))) :=
    (α i).family.geom.projection.mdifferentiableAt (by simp)
  have hfd := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := IB)
  rw [mfderiv_comp w hmd_pF hmd_comp, mfderiv_const] at hfd
  exact congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) w →L[ℝ] _ => L dw) hfd

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.LocalTrivSmooth
end
