import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.Basic

/-!
# Jointly Smooth Local Fibre Trivializations

Extends `LocalFibreTriv` with joint `C^∞` smoothness of `Φ : Q.B × ℂ → Q.T` around any
smooth point `p ∈ Q.F.smoothLocus` of a `CurvePatch g k`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2000000

/-- A jointly `C^∞` local fibre trivialization around a smooth point `p` of `Q : CurvePatch g k`,
extending `LocalFibreTriv` with joint `ContMDiffOn` smoothness of `Φ`. -/
structure JointFibreTriv {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B) (p : Q.T)
    extends LocalFibreTriv Q b₀ p where
  Φ_smooth : letI := Q.geom.base
    letI := Q.geom.total
    ContMDiffOn (𝓘(ℝ, BaseModel g k).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g k) ∞ Φ
      (U_B ×ˢ ball (0 : ℂ) R)

private lemma exists_splitting_functional_local {d : ℕ}
    (L : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ)) (hL : Function.Surjective L) :
    ∃ (lam : (Fin (d + 1) → ℂ) →L[ℂ] ℂ),
      ∃ e : (Fin (d + 1) → ℂ) ≃L[ℂ] (Fin d → ℂ) × ℂ,
        (e : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ) = L.prod lam := by
  have hker_dim : Module.finrank ℂ (LinearMap.ker (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ))) = 1 := by
    have hr := LinearMap.finrank_range_add_finrank_ker (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ))
    have hrange : LinearMap.range (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)) = ⊤ :=
      LinearMap.range_eq_top.mpr hL
    rw [hrange, finrank_top] at hr
    simp only [Module.finrank_fin_fun] at hr
    omega
  have hker_ne : LinearMap.ker (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)) ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hker_dim; exact Nat.zero_ne_one hker_dim
  obtain ⟨v₀, hv₀_mem, hv₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (d + 1), v₀ i₀ ≠ 0 := Function.ne_iff.mp hv₀_ne
  let lam : (Fin (d + 1) → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj (R := ℂ) i₀
  let P : (Fin (d + 1) → ℂ) →L[ℂ] (Fin d → ℂ) × ℂ := L.prod lam
  have hP_inj : Function.Injective (P : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) × ℂ) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro w hw
    have hwL : w ∈ LinearMap.ker (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)) := congrArg Prod.fst hw
    have hwlam : lam w = 0 := congrArg Prod.snd hw
    have hspan : Submodule.span ℂ ({v₀} : Set (Fin (d + 1) → ℂ)) =
        LinearMap.ker (L : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ)) :=
      Submodule.eq_of_le_of_finrank_eq
        ((Submodule.span_singleton_le_iff_mem _ _).mpr hv₀_mem)
        (by rw [finrank_span_singleton hv₀_ne, hker_dim])
    rw [← hspan, Submodule.mem_span_singleton] at hwL
    obtain ⟨c, rfl⟩ := hwL
    have hc : c * v₀ i₀ = 0 := by simpa [lam] using hwlam
    simp [(mul_eq_zero.mp hc).resolve_right hi₀]
  have hP_eq_dim : Module.finrank ℂ (Fin (d + 1) → ℂ) = Module.finrank ℂ ((Fin d → ℂ) × ℂ) := by
    simp [Module.finrank_prod, Module.finrank_fin_fun]
  have hP_bij : Function.Bijective (P : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) × ℂ) :=
    ⟨hP_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hP_eq_dim).mp hP_inj⟩
  let e : (Fin (d + 1) → ℂ) ≃L[ℂ] (Fin d → ℂ) × ℂ :=
    (LinearEquiv.ofBijective (P : (Fin (d + 1) → ℂ) →ₗ[ℂ] (Fin d → ℂ) × ℂ) hP_bij).toContinuousLinearEquiv
  exact ⟨lam, e, by ext x <;> rfl⟩

/-- Construct a jointly `C^∞` local fibre trivialization around a smooth point `p` of `Q`. -/
theorem exists_jointFibreTriv {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B) (p : Q.T)
    (hp_proj : Q.F.proj p = b₀)
    (hp_smooth : p ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)) :
    Nonempty (JointFibreTriv Q b₀ p) := by
  letI : IsManifold 𝓘(ℝ, BaseModel g k) ∞ Q.B := Q.geom.base
  letI : IsManifold 𝓘(ℝ, TotalModel g k) ∞ Q.T := Q.geom.total
  let φB := extChartAt 𝓘(ℂ, BaseModel g k) b₀
  let φT := extChartAt 𝓘(ℂ, TotalModel g k) p
  let x₀ : TotalModel g k := φT p
  let y₀ : BaseModel g k := φB b₀
  let π : TotalModel g k → BaseModel g k := φB ∘ Q.F.proj ∘ φT.symm
  have hπ_hol : ContDiffAt ℂ ω π x₀ := by
    have h := (contMDiffAt_iff.mp (Q.hol.contMDiffAt (x := p))).2
    simpa [writtenInExtChartAt, π, φB, φT, x₀, hp_proj, modelWithCornersSelf_coe, range_id,
      contDiffWithinAt_univ] using h
  have hπ_surj : Function.Surjective (fderiv ℂ π x₀) := by
    have hdiff_c : DifferentiableAt ℂ π x₀ := hπ_hol.differentiableAt (by simp)
    have hfderiv_eq : ∀ v, fderiv ℝ π x₀ v = fderiv ℂ π x₀ v := fun v =>
      congrArg (fun L : TotalModel g k →L[ℝ] BaseModel g k => L v)
        (hdiff_c.hasFDerivAt.restrictScalars ℝ).fderiv
    have hmf : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj p = fderiv ℝ π x₀ := by
      have hmd : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj p :=
        Q.geom.projection.mdifferentiableAt (x := p) (by simp)
      rw [mfderiv, if_pos hmd]
      simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, writtenInExtChartAt,
        hp_proj]
      rfl
    intro w
    obtain ⟨v, hv⟩ := hp_smooth w
    exact ⟨v, by rw [← hfderiv_eq v, ← hmf]; exact hv⟩
  obtain ⟨lam, e, he⟩ := exists_splitting_functional_local (fderiv ℂ π x₀) hπ_surj
  let Ψ : TotalModel g k → BaseModel g k × ℂ := fun x => (π x, lam (x - x₀))
  have hΨ_hol : ContDiffAt ℂ ω Ψ x₀ :=
    hπ_hol.prod ((lam.contDiff.contDiffAt).comp x₀ (contDiffAt_id.sub contDiffAt_const))
  have hΨ_fderiv : HasStrictFDerivAt Ψ (e : TotalModel g k →L[ℂ] BaseModel g k × ℂ) x₀ := by
    have h1 : HasStrictFDerivAt π (fderiv ℂ π x₀) x₀ := hπ_hol.hasStrictFDerivAt (by simp)
    have h2 : HasStrictFDerivAt (fun x => lam (x - x₀)) lam x₀ := by
      simpa using lam.hasStrictFDerivAt.comp x₀ ((hasStrictFDerivAt_id x₀).sub_const x₀)
    have h3 := h1.prod h2
    rwa [← he] at h3
  let hloc := hΨ_fderiv.toPartialHomeomorph Ψ
  have hx₀_src : x₀ ∈ hloc.source := hΨ_fderiv.mem_toPartialHomeomorph_source
  have hΨ_x₀ : Ψ x₀ = (y₀, 0) := by simp [Ψ, π, x₀, y₀, φT, φB, hp_proj]
  have hy₀_tgt : (y₀, (0 : ℂ)) ∈ hloc.target := hΨ_x₀ ▸ hloc.map_source hx₀_src
  have hsymm0 : hloc.symm (y₀, (0 : ℂ)) = x₀ := by rw [← hΨ_x₀]; exact hloc.left_inv hx₀_src
  have hsymm_hol : ContDiffAt ℂ ω hloc.symm (y₀, (0 : ℂ)) := by
    simpa [hloc, hΨ_x₀] using hΨ_hol.to_localInverse hΨ_fderiv.hasFDerivAt
  have hV_nhds : {y | ContDiffAt ℂ ω hloc.symm y} ∈ 𝓝 (y₀, (0 : ℂ)) :=
    hsymm_hol.eventually (by simp)
  have hV_hol : ∀ {y}, y ∈ {y | ContDiffAt ℂ ω hloc.symm y} → ContDiffAt ℂ ω hloc.symm y :=
    fun h => h
  obtain ⟨V₀, hV₀_sub, hV₀_open, hy₀_V₀⟩ := _root_.mem_nhds_iff.mp hV_nhds
  let S_good : Set (TotalModel g k) :=
    hloc.source ∩ φT.target ∩
      φT.symm ⁻¹' (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩
        Q.F.proj ⁻¹' φB.source)
  have hS_open : IsOpen S_good := by
    have hsm_inter : IsOpen (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩
        Q.F.proj ⁻¹' φB.source) :=
      Q.geom.open_smooth.inter (Q.F.proj_continuous.isOpen_preimage _ (isOpen_extChartAt_source b₀))
    have h2 : IsOpen (φT.target ∩ φT.symm ⁻¹'
        (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩ Q.F.proj ⁻¹' φB.source)) :=
      (continuousOn_extChartAt_symm p).isOpen_inter_preimage (isOpen_extChartAt_target p) hsm_inter
    have heq : S_good = hloc.source ∩ (φT.target ∩ φT.symm ⁻¹'
        (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩ Q.F.proj ⁻¹' φB.source)) := by
      ext x; simp [S_good]; tauto
    rw [heq]; exact hloc.open_source.inter h2
  have hx₀_S : x₀ ∈ S_good := by
    refine ⟨⟨hx₀_src, mem_extChartAt_target p⟩, ?_, ?_⟩
    · show φT.symm (φT p) ∈ Q.F.smoothLocus _ _
      rw [φT.left_inv (mem_extChartAt_source p)]; exact hp_smooth
    · show Q.F.proj (φT.symm (φT p)) ∈ φB.source
      rw [φT.left_inv (mem_extChartAt_source p), hp_proj]; exact mem_extChartAt_source b₀
  let T_good : Set (BaseModel g k × ℂ) :=
    hloc.target ∩ V₀ ∩ hloc.symm ⁻¹' S_good
  have hT_open : IsOpen T_good := by
    have h1 : IsOpen (hloc.target ∩ hloc.symm ⁻¹' S_good) :=
      hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target hS_open
    have heq : T_good = (hloc.target ∩ hloc.symm ⁻¹' S_good) ∩ V₀ := by
      ext q; simp [T_good]; tauto
    rw [heq]; exact h1.inter hV₀_open
  have hy₀_T : (y₀, (0 : ℂ)) ∈ T_good :=
    ⟨⟨hy₀_tgt, hy₀_V₀⟩, by change hloc.symm (y₀, 0) ∈ S_good; rwa [hsymm0]⟩
  obtain ⟨U_y, U_z, hUy_open, hUz_open, hy₀_Uy, h0_Uz, hprod_sub⟩ :=
    isOpen_prod_iff.mp hT_open y₀ 0 hy₀_T
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUz_open 0 h0_Uz
  let U_B : Set Q.B := φB.source ∩ φB ⁻¹' U_y
  have hUB_open : IsOpen U_B :=
    (continuousOn_extChartAt b₀).isOpen_inter_preimage (isOpen_extChartAt_source b₀) hUy_open
  have hb₀_UB : b₀ ∈ U_B := ⟨mem_extChartAt_source b₀, hy₀_Uy⟩
  let Φ : Q.B × ℂ → Q.T := fun bz => φT.symm (hloc.symm (φB bz.1, bz.2))
  let coord : Q.T → ℂ := fun w => lam (φT w - x₀)
  let W_T : Set Q.T :=
    φT.source ∩ φT ⁻¹' (S_good ∩ hloc ⁻¹' (U_y ×ˢ ball (0 : ℂ) R))
  have hWT_open : IsOpen W_T := by
    have h1 : IsOpen (S_good ∩ hloc ⁻¹' (U_y ×ˢ ball (0 : ℂ) R)) :=
      (hloc.continuousOn.mono fun _ h => h.1.1).isOpen_inter_preimage hS_open
        (hUy_open.prod isOpen_ball)
    exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) h1
  have hp_WT : p ∈ W_T := by
    refine ⟨mem_extChartAt_source p, hx₀_S, ?_⟩
    change hloc x₀ ∈ U_y ×ˢ ball 0 R
    change Ψ x₀ ∈ U_y ×ˢ ball 0 R
    rw [hΨ_x₀]
    exact ⟨hy₀_Uy, Metric.mem_ball_self hR_pos⟩
  have hprod_in : ∀ b ∈ U_B, ∀ z ∈ ball (0 : ℂ) R,
      (φB b, z) ∈ hloc.target ∧ hloc.symm (φB b, z) ∈ S_good ∧ (φB b, z) ∈ V₀ := by
    intro b hb z hz
    have hT := hprod_sub (mk_mem_prod hb.2 (hball_sub hz))
    exact ⟨hT.1.1, hT.2, hT.1.2⟩
  refine ⟨{
    U_B := U_B
    W_T := W_T
    R := R
    R_pos := hR_pos
    U_B_open := hUB_open
    W_T_open := hWT_open
    b₀_mem := hb₀_UB
    p_mem := hp_WT
    W_T_smooth := fun w hw => by
      have h := hw.2.1.2.1
      rwa [φT.left_inv hw.1] at h
    Φ := Φ
    coord := coord
    Φ_center := by simp [Φ, y₀, hsymm0, x₀, φT.left_inv (mem_extChartAt_source p)]
    Φ_cont := by
      have h1 : ContinuousOn (fun bz : Q.B × ℂ => (φB bz.1, bz.2)) (U_B ×ˢ ball 0 R) :=
        ((continuousOn_extChartAt b₀).comp continuousOn_fst (fun _ h => h.1.1)).prod
          continuousOn_snd
      have h2 : ContinuousOn (fun bz : Q.B × ℂ => hloc.symm (φB bz.1, bz.2)) (U_B ×ˢ ball 0 R) :=
        hloc.continuousOn_symm.comp h1 (fun bz h => (hprod_in bz.1 h.1 bz.2 h.2).1)
      exact (continuousOn_extChartAt_symm p).comp h2 (fun bz h => (hprod_in bz.1 h.1 bz.2 h.2).2.1.1.2)
    coord_cont :=
      (lam.continuous.comp_continuousOn ((continuousOn_extChartAt p).sub continuousOn_const)).mono
        (fun _ h => h.1)
    coord_hol := by
      have h1 : ContMDiffOn 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω φT W_T :=
        contMDiffOn_extChartAt.mono (fun _ h => by simpa [φT, extChartAt_source] using h.1)
      have h2 : ContMDiff 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω (fun x => lam (x - x₀)) :=
        (lam.contDiff.comp (contDiff_id.sub contDiff_const)).contMDiff
      exact h2.comp_contMDiffOn h1
    Φ_proj := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      have h1 : π (hloc.symm (φB b, z)) = φB b := congrArg Prod.fst (hloc.right_inv htgt)
      have hproj_src : Q.F.proj (Φ (b, z)) ∈ φB.source := hS.2.2
      exact φB.injOn hproj_src hb.1 h1
    Φ_mem := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      refine ⟨φT.map_target hS.1.2, ?_, ?_⟩
      · show φT (φT.symm (hloc.symm (φB b, z))) ∈ S_good
        rwa [φT.right_inv hS.1.2]
      · show hloc (φT (φT.symm (hloc.symm (φB b, z)))) ∈ U_y ×ˢ ball 0 R
        rw [φT.right_inv hS.1.2, hloc.right_inv htgt]
        exact ⟨hb.2, hz⟩
    W_T_proj := fun w hw => by
      have h1 : Q.F.proj w ∈ φB.source := by
        have h := hw.2.1.2.2; rwa [φT.left_inv hw.1] at h
      have h2 : φB (Q.F.proj w) ∈ U_y := by
        have h := hw.2.2.1
        simpa [hloc, Ψ, π, φT.left_inv hw.1] using h
      exact ⟨h1, h2⟩
    W_T_coord := fun w hw => by
      simpa [hloc, Ψ, coord] using hw.2.2.2
    coord_Φ := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      have h1 : lam (hloc.symm (φB b, z) - x₀) = z := congrArg Prod.snd (hloc.right_inv htgt)
      simpa [coord, Φ, φT.right_inv hS.1.2] using h1
    Φ_coord := fun w hw => by
      have hΨw : (φB (Q.F.proj w), coord w) = hloc (φT w) := by
        simp [hloc, Ψ, π, coord, φT.left_inv hw.1]
      simp only [Φ, hΨw, hloc.left_inv hw.2.1.1.1, φT.left_inv hw.1]
    Φ_hol := fun b hb z hz => by
      obtain ⟨_, hS, hV⟩ := hprod_in b hb z hz
      have h2 : ContDiffAt ℂ ω (fun z' : ℂ => hloc.symm (φB b, z')) z :=
        (hV_hol (hV₀_sub hV)).comp z (contDiffAt_const.prod contDiffAt_id)
      have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω φT.symm
          (hloc.symm (φB b, z)) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, TotalModel g k)) (x := p)).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hS.1.2)
      exact (h3.comp z h2.contMDiffAt).contMDiffWithinAt
    Φ_smooth := fun bz hbz => by
      obtain ⟨_, hS, hV⟩ := hprod_in bz.1 hbz.1 bz.2 hbz.2
      have h1 : ContMDiffAt (𝓘(ℂ, BaseModel g k).prod 𝓘(ℂ, ℂ))
          (𝓘(ℂ, BaseModel g k).prod 𝓘(ℂ, ℂ)) ω (fun q : Q.B × ℂ => (φB q.1, q.2)) bz :=
        ((contMDiffAt_extChartAt' (I := 𝓘(ℂ, BaseModel g k))
          (by simpa [φB, extChartAt_source] using hbz.1.1)).comp bz contMDiffAt_fst).prod_mk
          contMDiffAt_snd
      have h2 : ContMDiffAt (𝓘(ℂ, BaseModel g k).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g k) ω hloc.symm
          (φB bz.1, bz.2) := by
        rw [contMDiffAt_iff]
        refine ⟨(hV_hol (hV₀_sub hV)).continuousAt, ?_⟩
        simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ,
          extChartAt_prod, extChartAt_model_space_eq_id] using (hV_hol (hV₀_sub hV))
      have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω φT.symm
          (hloc.symm (φB bz.1, bz.2)) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, TotalModel g k)) (x := p)).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hS.1.2)
      have hhol : ContMDiffAt (𝓘(ℂ, BaseModel g k).prod 𝓘(ℂ, ℂ)) 𝓘(ℂ, TotalModel g k) ω Φ bz :=
        h3.comp bz (h2.comp bz h1)
      have hreal : ContMDiffAt (𝓘(ℝ, BaseModel g k).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, TotalModel g k) ∞ Φ bz := by
        rw [contMDiffAt_iff] at hhol ⊢
        exact ⟨hhol.1, (hhol.2.restrict_scalars ℝ).of_le le_top⟩
      exact hreal.contMDiffWithinAt
  }⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
