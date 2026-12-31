import ImplicitAtlas.Specs.Full.GW.StableMaps
import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
# Holomorphic Local Fibre Trivializations on Smooth Points of a Curve Patch

Given a holomorphic `CurvePatch g k` (`Q`) and a smooth point `p ∈ Q.F.smoothLocus` over `b₀`,
constructs a local biholomorphic trivialization `Φ : Q.B × ℂ → Q.T` on `U_B ×ˢ ball 0 R`
such that `Φ (b₀, 0) = p`, `Q.F.proj (Φ (b, z)) = b`, `Φ` maps `U_B ×ˢ ball 0 R` homeomorphically
onto an open neighborhood `W_T ⊆ Q.F.smoothLocus` of `p`, and for each `b ∈ U_B`, the unique
lift `ψ_b : ℂ → (Q.geom.norm b).surface.carrier` of `z ↦ Φ (b, z)` is `ℂ`-holomorphic on
`ball 0 R` with surjective real derivative.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart

private lemma contDiffAt_writtenInExtChartAt_of_contMDiffAt
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    ContDiffAt ℂ ω (writtenInExtChartAt 𝓘(ℂ, E) 𝓘(ℂ, F) x f) (extChartAt 𝓘(ℂ, E) x x) := by
  have h := (contMDiffAt_iff.mp hf).2
  simpa [modelWithCornersSelf_coe, range_id, contDiffWithinAt_univ] using h

private lemma mfderiv_eq_fderiv_written
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) f x =
      fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, E) x x) := by
  rw [mfderiv, if_pos hf]
  simp [modelWithCornersSelf_coe, range_id, fderivWithin_univ]

private lemma mdifferentiableAt_real_of_hol
    {E F M N : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
    {f : M → N} {x : M} (hf : ContMDiffAt 𝓘(ℂ, E) 𝓘(ℂ, F) ω f x) :
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) f x := by
  have hc : ContinuousAt f x := hf.continuousAt
  have hd := contDiffAt_writtenInExtChartAt_of_contMDiffAt hf
  have hdr : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, F) x f) (extChartAt 𝓘(ℝ, E) x x) :=
    (hd.differentiableAt (by simp)).restrictScalars ℝ
  exact ⟨hc.continuousWithinAt, by simpa [modelWithCornersSelf_coe, range_id] using hdr.differentiableWithinAt⟩

private lemma exists_splitting_functional {d : ℕ}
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

/-- Local holomorphic fibre trivialization around a smooth point of a `CurvePatch`. -/
structure LocalFibreTriv {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B) (p : Q.T) where
  U_B : Set Q.B
  W_T : Set Q.T
  R : ℝ
  R_pos : 0 < R
  U_B_open : IsOpen U_B
  W_T_open : IsOpen W_T
  b₀_mem : b₀ ∈ U_B
  p_mem : p ∈ W_T
  W_T_smooth : W_T ⊆ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)
  Φ : Q.B × ℂ → Q.T
  coord : Q.T → ℂ
  Φ_center : Φ (b₀, 0) = p
  Φ_cont : ContinuousOn Φ (U_B ×ˢ ball (0 : ℂ) R)
  coord_cont : ContinuousOn coord W_T
  coord_hol : ContMDiffOn 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω coord W_T
  Φ_proj : ∀ b ∈ U_B, ∀ z ∈ ball (0 : ℂ) R, Q.F.proj (Φ (b, z)) = b
  Φ_mem : ∀ b ∈ U_B, ∀ z ∈ ball (0 : ℂ) R, Φ (b, z) ∈ W_T
  W_T_proj : ∀ w ∈ W_T, Q.F.proj w ∈ U_B
  W_T_coord : ∀ w ∈ W_T, coord w ∈ ball (0 : ℂ) R
  coord_Φ : ∀ b ∈ U_B, ∀ z ∈ ball (0 : ℂ) R, coord (Φ (b, z)) = z
  Φ_coord : ∀ w ∈ W_T, Φ (Q.F.proj w, coord w) = w
  Φ_hol : ∀ b ∈ U_B, ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g k) ω (fun z => Φ (b, z)) (ball (0 : ℂ) R)

/-- Construction of a local holomorphic fibre trivialization around any smooth point `p`
of a `CurvePatch g k`. -/
theorem exists_localFibreTriv {g k : ℕ} (Q : CurvePatch g k) (b₀ : Q.B) (p : Q.T)
    (hp_proj : Q.F.proj p = b₀)
    (hp_smooth : p ∈ Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k)) :
    Nonempty (LocalFibreTriv Q b₀ p) := by
  let φB := extChartAt 𝓘(ℂ, BaseModel g k) b₀
  let φT := extChartAt 𝓘(ℂ, TotalModel g k) p
  let x₀ : TotalModel g k := φT p
  let y₀ : BaseModel g k := φB b₀
  let π : TotalModel g k → BaseModel g k := φB ∘ Q.F.proj ∘ φT.symm
  have hπ_hol : ContDiffAt ℂ ω π x₀ := by
    have h := contDiffAt_writtenInExtChartAt_of_contMDiffAt (Q.hol.contMDiffAt (x := p))
    simpa [writtenInExtChartAt, π, φB, φT, x₀, hp_proj] using h
  have hπ_surj : Function.Surjective (fderiv ℂ π x₀) := by
    have hdiff_c : DifferentiableAt ℂ π x₀ := hπ_hol.differentiableAt (by simp)
    have hfderiv_eq : ∀ v, fderiv ℝ π x₀ v = fderiv ℂ π x₀ v := fun v =>
      congrArg (fun L : TotalModel g k →L[ℝ] BaseModel g k => L v)
        (hdiff_c.hasFDerivAt.restrictScalars ℝ).fderiv
    have hmf : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj p = fderiv ℝ π x₀ := by
      have h := mfderiv_eq_fderiv_written (Q.geom.projection.mdifferentiableAt (x := p) (by simp))
      simpa [writtenInExtChartAt, π, φB, φT, x₀, hp_proj] using h
    intro w
    obtain ⟨v, hv⟩ := hp_smooth w
    exact ⟨v, by rw [← hfderiv_eq v, ← hmf]; exact hv⟩
  obtain ⟨lam, e, he⟩ := exists_splitting_functional (fderiv ℂ π x₀) hπ_surj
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
  let S_good : Set (TotalModel g k) := hloc.source ∩ φT.target ∩
    φT.symm ⁻¹' (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩
      Q.F.proj ⁻¹' φB.source)
  have hS_open : IsOpen S_good := by
    have h1 : IsOpen (Q.F.smoothLocus 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) ∩
        Q.F.proj ⁻¹' φB.source) :=
      Q.geom.open_smooth.inter (Q.F.proj_continuous.isOpen_preimage _ (isOpen_extChartAt_source _))
    have h2 := (continuousOn_extChartAt_symm (I := 𝓘(ℂ, TotalModel g k)) p).isOpen_inter_preimage
      (isOpen_extChartAt_target p) h1
    convert hloc.open_source.inter h2 using 1
    ext x; simp [S_good, φT, and_assoc]
  have hx₀_S : x₀ ∈ S_good :=
    ⟨⟨hx₀_src, mem_extChartAt_target p⟩,
      by simp [x₀, φT, hp_smooth, hp_proj, φB, mem_extChartAt_source]⟩
  obtain ⟨V_hol, hV_hol, hV_open, hV_mem⟩ := _root_.mem_nhds_iff.mp (hsymm_hol.eventually (by simp))
  have hT_open : IsOpen (hloc.target ∩ hloc.symm ⁻¹' S_good ∩ V_hol ∩ (φB.target ×ˢ Set.univ)) :=
    ((hloc.continuousOn_symm.isOpen_inter_preimage hloc.open_target hS_open).inter hV_open).inter
      ((isOpen_extChartAt_target _).prod isOpen_univ)
  have hy₀_T : (y₀, (0 : ℂ)) ∈
      hloc.target ∩ hloc.symm ⁻¹' S_good ∩ V_hol ∩ (φB.target ×ˢ Set.univ) :=
    ⟨⟨⟨hy₀_tgt, by simpa [hsymm0] using hx₀_S⟩, hV_mem⟩, mem_extChartAt_target b₀, trivial⟩
  obtain ⟨V_B, V_C, hVB_open, hVC_open, hy₀_VB, h0_VC, hprod_sub⟩ :=
    isOpen_prod_iff.mp hT_open y₀ 0 hy₀_T
  obtain ⟨R, hR_pos, hball_sub⟩ := Metric.isOpen_iff.mp hVC_open 0 h0_VC
  let U_B : Set Q.B := φB.source ∩ φB ⁻¹' V_B
  let Φ : Q.B × ℂ → Q.T := fun q => φT.symm (hloc.symm (φB q.1, q.2))
  let coord : Q.T → ℂ := fun w => lam (φT w - x₀)
  let W_T : Set Q.T := φT.source ∩ φT ⁻¹' (hloc.source ∩ hloc ⁻¹' (V_B ×ˢ ball (0 : ℂ) R))
  have hprod_in : ∀ b ∈ U_B, ∀ z ∈ ball (0 : ℂ) R,
      (φB b, z) ∈ hloc.target ∧ hloc.symm (φB b, z) ∈ S_good ∧ (φB b, z) ∈ V_hol := by
    intro b hb z hz
    have hmem := hprod_sub (show (φB b, z) ∈ V_B ×ˢ V_C from ⟨hb.2, hball_sub hz⟩)
    exact ⟨hmem.1.1.1, hmem.1.1.2, hmem.1.2⟩
  have hWT_sub_S : ∀ w ∈ W_T, φT w ∈ S_good := by
    intro w hw
    have hmem : hloc.symm (hloc (φT w)) ∈ S_good :=
      (hprod_sub (show hloc (φT w) ∈ V_B ×ˢ V_C from ⟨hw.2.2.1, hball_sub hw.2.2.2⟩)).1.1.2
    rwa [hloc.left_inv hw.2.1] at hmem
  have hcoord_hol : ContMDiffOn 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, ℂ) ω coord W_T := fun w hw =>
    (((lam.contDiff.contDiffAt).comp (φT w) (contDiffAt_id.sub contDiffAt_const)).contMDiffAt.comp w
      (contMDiffAt_extChartAt' (I := 𝓘(ℂ, TotalModel g k))
        (by simpa [φT, extChartAt_source] using hw.1))).contMDiffWithinAt
  exact ⟨{
    U_B := U_B
    W_T := W_T
    R := R
    R_pos := hR_pos
    U_B_open := (continuousOn_extChartAt b₀).isOpen_inter_preimage (isOpen_extChartAt_source b₀) hVB_open
    W_T_open := (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (hloc.continuousOn.isOpen_inter_preimage hloc.open_source (hVB_open.prod isOpen_ball))
    b₀_mem := ⟨mem_extChartAt_source b₀, hy₀_VB⟩
    p_mem := ⟨mem_extChartAt_source p, hx₀_src,
      by show hloc x₀ ∈ V_B ×ˢ ball (0 : ℂ) R; change Ψ x₀ ∈ _; rw [hΨ_x₀]; exact ⟨hy₀_VB, mem_ball_self hR_pos⟩⟩
    W_T_smooth := fun w hw => by
      have h := (hWT_sub_S w hw).2.1; rwa [φT.left_inv hw.1] at h
    Φ := Φ
    coord := coord
    Φ_center := by simp [Φ, y₀, hsymm0, x₀, φT]
    Φ_cont := (continuousOn_extChartAt_symm p).comp
      (hloc.continuousOn_symm.comp
        (ContinuousOn.prod
          ((continuousOn_extChartAt b₀).comp continuousOn_fst (fun q hq => hq.1.1))
          continuousOn_snd)
        (fun q hq => (hprod_in q.1 hq.1 q.2 hq.2).1))
      (fun q hq => (hprod_in q.1 hq.1 q.2 hq.2).2.1.1.2)
    coord_cont := hcoord_hol.continuousOn
    coord_hol := hcoord_hol
    Φ_proj := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      exact φB.injOn hS.2.2 hb.1 (congrArg Prod.fst (hloc.right_inv htgt))
    Φ_mem := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      refine ⟨φT.map_target hS.1.2, by rw [φT.right_inv hS.1.2]; exact hS.1.1, ?_⟩
      show hloc (φT (φT.symm (hloc.symm (φB b, z)))) ∈ V_B ×ˢ ball (0 : ℂ) R
      rw [φT.right_inv hS.1.2, hloc.right_inv htgt]
      exact ⟨hb.2, hz⟩
    W_T_proj := fun w hw =>
      ⟨by have h := (hWT_sub_S w hw).2.2; rwa [φT.left_inv hw.1] at h,
       by simpa [hloc, Ψ, π, φT.left_inv hw.1] using hw.2.2.1⟩
    W_T_coord := fun w hw => by simpa [hloc, Ψ, coord] using hw.2.2.2
    coord_Φ := fun b hb z hz => by
      obtain ⟨htgt, hS, _⟩ := hprod_in b hb z hz
      have h1 : lam (hloc.symm (φB b, z) - x₀) = z := congrArg Prod.snd (hloc.right_inv htgt)
      simpa [coord, Φ, φT.right_inv hS.1.2] using h1
    Φ_coord := fun w hw => by
      have hΨw : (φB (Q.F.proj w), coord w) = hloc (φT w) := by
        simp [hloc, Ψ, π, coord, φT.left_inv hw.1]
      simp only [Φ, hΨw, hloc.left_inv hw.2.1, φT.left_inv hw.1]
    Φ_hol := fun b hb z hz => by
      obtain ⟨_, hS, hV⟩ := hprod_in b hb z hz
      have h2 : ContDiffAt ℂ ω (fun z' : ℂ => hloc.symm (φB b, z')) z :=
        (show ContDiffAt ℂ ω hloc.symm (φB b, z) from hV_hol hV).comp z (contDiffAt_const.prod contDiffAt_id)
      have h3 : ContMDiffAt 𝓘(ℂ, TotalModel g k) 𝓘(ℂ, TotalModel g k) ω φT.symm
          (hloc.symm (φB b, z)) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, TotalModel g k)) (x := p)).contMDiffAt
          ((isOpen_extChartAt_target p).mem_nhds hS.1.2)
      exact (h3.comp z h2.contMDiffAt).contMDiffWithinAt
  }⟩

/-- For any `b ∈ triv.U_B`, the unique lift of `z ↦ triv.Φ (b, z)` to the normalizing surface
`(Q.geom.norm b).surface.carrier` is `ℂ`-holomorphic on `ball 0 triv.R` and has surjective
real derivative at every point. -/
theorem LocalFibreTriv.lift_norm_hol {g k : ℕ} {Q : CurvePatch g k} {b₀ : Q.B} {p : Q.T}
    (triv : LocalFibreTriv Q b₀ p) (hQ : CurvePatchHolomorphic Q) {b : Q.B} (hb : b ∈ triv.U_B) :
    ∃ ψ : ℂ → (Q.geom.norm b).surface.carrier,
      (∀ z ∈ ball (0 : ℂ) triv.R, ((Q.geom.norm b).ν (ψ z)).val = triv.Φ (b, z)) ∧
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ (ball (0 : ℂ) triv.R) ∧
      ∀ z ∈ ball (0 : ℂ) triv.R,
        Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z) := by
  let N := Q.geom.norm b
  have hex : ∀ z : ℂ, ∃ w : N.surface.carrier,
      z ∈ ball (0 : ℂ) triv.R → (N.ν w).val = triv.Φ (b, z) := fun z => by
    by_cases hz : z ∈ ball (0 : ℂ) triv.R
    · obtain ⟨w, hw⟩ := N.onto ⟨triv.Φ (b, z), triv.Φ_proj b hb z hz⟩
      exact ⟨w, fun _ => congrArg Subtype.val hw⟩
    · exact ⟨N.surface.nonempty.some, fun h => (hz h).elim⟩
  choose ψ hψ using hex
  have hhol_at : ∀ z₀ ∈ ball (0 : ℂ) triv.R,
      ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ z₀ ∧
      Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀) := by
    intro z₀ hz₀
    let w₀ := ψ z₀
    have hw₀_val : (N.ν w₀).val = triv.Φ (b, z₀) := hψ z₀ hz₀
    have hw₀_WT : (N.ν w₀).val ∈ triv.W_T := hw₀_val ▸ triv.Φ_mem b hb z₀ hz₀
    let gfun : N.surface.carrier → ℂ := fun w => triv.coord (N.ν w).val
    have hg_hol : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω gfun w₀ :=
      (triv.coord_hol.contMDiffAt (triv.W_T_open.mem_nhds hw₀_WT)).comp w₀ (hQ b).contMDiffAt
    have hg_val : gfun w₀ = z₀ := by simp [gfun, hw₀_val, triv.coord_Φ b hb z₀ hz₀]
    have hg_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gfun w₀) := by
      have hΦ_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => triv.Φ (b, z)) z₀ :=
        mdifferentiableAt_real_of_hol ((triv.Φ_hol b hb).contMDiffAt (isOpen_ball.mem_nhds hz₀))
      have hcoord_diff : MDifferentiableAt 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) triv.coord (triv.Φ (b, z₀)) :=
        mdifferentiableAt_real_of_hol (triv.coord_hol.contMDiffAt (triv.W_T_open.mem_nhds (triv.Φ_mem b hb z₀ hz₀)))
      have hcomp_id : mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, ℂ) triv.coord (triv.Φ (b, z₀)) ∘L
          mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => triv.Φ (b, z)) z₀ =
          ContinuousLinearMap.id ℝ ℂ := by
        have hev : (fun z => triv.coord (triv.Φ (b, z))) =ᶠ[𝓝 z₀] id :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀) (fun z hz => triv.coord_Φ b hb z hz)
        rw [← mfderiv_comp z₀ hcoord_diff hΦ_diff]
        simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
      have hΦ_vert : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => triv.Φ (b, z)) z₀ v ∈
          Q.F.vertical 𝓘(ℝ, BaseModel g k) 𝓘(ℝ, TotalModel g k) (N.ν w₀).val := fun v => by
        rw [hw₀_val]
        change mfderiv 𝓘(ℝ, TotalModel g k) 𝓘(ℝ, BaseModel g k) Q.F.proj (triv.Φ (b, z₀))
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, TotalModel g k) (fun z => triv.Φ (b, z)) z₀ v) = 0
        have hev : (Q.F.proj ∘ fun z => triv.Φ (b, z)) =ᶠ[𝓝 z₀] fun _ => b :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀) (fun z hz => triv.Φ_proj b hb z hz)
        have hcomp := mfderiv_comp z₀ (Q.geom.projection.mdifferentiableAt (by simp)) hΦ_diff
        have h0 := hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, BaseModel g k))
        have hzero : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, BaseModel g k) (fun _ : ℂ => b) z₀ = 0 := mfderiv_const
        have htot := hcomp.symm.trans (h0.trans hzero)
        exact congrArg (fun L : ℂ →L[ℝ] BaseModel g k => L v) htot
      intro v
      obtain ⟨u, hu⟩ := N.spans w₀ (triv.W_T_smooth hw₀_WT) _ (hΦ_vert v)
      refine ⟨u, ?_⟩
      have hcomp := mfderiv_comp w₀ (by rwa [hw₀_val]) (N.smooth.mdifferentiableAt (by simp))
      have h1 := congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) w₀ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (gfun w₀) => L u) hcomp
      dsimp only at h1
      change (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (triv.coord ∘ fun z => (N.ν z).val) w₀) u = v
      exact h1.trans (by
        rw [ContinuousLinearMap.comp_apply, hu, hw₀_val]
        simpa [ContinuousLinearMap.comp_apply] using congrArg (fun L : ℂ →L[ℝ] ℂ => L v) hcomp_id)
    let φN := extChartAt 𝓘(ℂ, ℂ) w₀
    let gchart : ℂ → ℂ := gfun ∘ φN.symm
    have hgchart_hol : ContDiffAt ℂ ω gchart (φN w₀) := by
      simpa [writtenInExtChartAt, gchart, φN, extChartAt_model_space_eq_id] using
        contDiffAt_writtenInExtChartAt_of_contMDiffAt hg_hol
    have hgchart_deriv_ne : deriv gchart (φN w₀) ≠ 0 := by
      intro h0
      have hfr0 : fderiv ℝ gchart (φN w₀) = 0 := by
        have h1 := (hgchart_hol.differentiableAt (by simp)).hasFDerivAt.restrictScalars ℝ
        rw [show fderiv ℂ gchart (φN w₀) = 0 from by ext; simp [h0]] at h1
        exact h1.fderiv
      have hmf0 : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gfun w₀ = 0 := by
        have h := mfderiv_eq_fderiv_written (mdifferentiableAt_real_of_hol hg_hol)
        simpa [writtenInExtChartAt, extChartAt_model_space_eq_id, gchart, φN] using h.trans hfr0
      let one_c : ℂ := 1
      obtain ⟨u, hu⟩ := hg_surj one_c
      have h01 : (0 : ℂ) = one_c := by simpa [hmf0] using hu
      exact one_ne_zero h01.symm
    have hbij : Function.Bijective (fderiv ℂ gchart (φN w₀)) := by
      rw [show fderiv ℂ gchart (φN w₀) = (deriv gchart (φN w₀)) • ContinuousLinearMap.id ℂ ℂ from by
        ext; simp [mul_comm]]
      exact ⟨fun a b h => mul_left_cancel₀ hgchart_deriv_ne (by simpa using h),
        fun y => ⟨(deriv gchart (φN w₀))⁻¹ * y, by simp [mul_inv_cancel_left₀ hgchart_deriv_ne]⟩⟩
    let e_c : ℂ ≃L[ℂ] ℂ :=
      (LinearEquiv.ofBijective (fderiv ℂ gchart (φN w₀)).toLinearMap hbij).toContinuousLinearEquiv
    have hstrict' : HasStrictFDerivAt gchart (e_c : ℂ →L[ℂ] ℂ) (φN w₀) :=
      hgchart_hol.hasStrictFDerivAt (by simp)
    let hinv := hstrict'.toPartialHomeomorph gchart
    have hsymm0 : hinv.symm z₀ = φN w₀ := by
      simpa [hinv, gchart, φN, hg_val] using hinv.left_inv hstrict'.mem_toPartialHomeomorph_source
    have hinv_hol : ContDiffAt ℂ ω hinv.symm z₀ := by
      simpa [hinv, gchart, φN, hg_val] using hgchart_hol.to_localInverse hstrict'.hasFDerivAt
    have hψ_eq : ψ =ᶠ[𝓝 z₀] fun z => φN.symm (hinv.symm z) := by
      have hmem2 : hinv.target ∈ 𝓝 z₀ := hinv.open_target.mem_nhds
        (by simpa [hinv, gchart, φN, hg_val] using hinv.map_source hstrict'.mem_toPartialHomeomorph_source)
      have hmem3 : hinv.symm ⁻¹' φN.target ∈ 𝓝 z₀ :=
        (hinv.continuousOn_symm.continuousAt hmem2).preimage_mem_nhds
          (by rw [hsymm0]; exact (isOpen_extChartAt_target w₀).mem_nhds (mem_extChartAt_target w₀))
      have hmem4 : (fun z => (N.ν (φN.symm (hinv.symm z))).val) ⁻¹' triv.W_T ∈ 𝓝 z₀ := by
        have h3 : ContinuousAt hinv.symm z₀ := hinv.continuousOn_symm.continuousAt hmem2
        have h2 : ContinuousAt φN.symm (hinv.symm z₀) := by
          rw [hsymm0]
          exact (continuousOn_extChartAt_symm w₀).continuousAt
            ((isOpen_extChartAt_target w₀).mem_nhds (mem_extChartAt_target w₀))
        have h23 : ContinuousAt (fun z => φN.symm (hinv.symm z)) z₀ := h2.comp h3
        have h1 : ContinuousAt (fun w => (N.ν w).val) (φN.symm (hinv.symm z₀)) :=
          (continuous_subtype_val.comp N.continuous).continuousAt
        have hcont : ContinuousAt (fun z => (N.ν (φN.symm (hinv.symm z))).val) z₀ :=
          ContinuousAt.comp (g := fun w => (N.ν w).val) (f := fun z => φN.symm (hinv.symm z)) h1 h23
        have hval0 : (N.ν (φN.symm (hinv.symm z₀))).val = (N.ν w₀).val := by
          rw [hsymm0, φN.left_inv (mem_extChartAt_source w₀)]
        exact hcont.preimage_mem_nhds (by rw [hval0]; exact triv.W_T_open.mem_nhds hw₀_WT)
      filter_upwards [isOpen_ball.mem_nhds hz₀, hmem2, hmem3, hmem4] with z hz1 hz2 _ hz4
      let w' := φN.symm (hinv.symm z)
      have hνw' : (N.ν w').val = triv.Φ (b, z) := by
        have h1 := triv.Φ_coord (N.ν w').val hz4
        rw [(N.ν w').property] at h1
        have hgw' : triv.coord (N.ν w').val = z := hinv.right_inv hz2
        rw [hgw'] at h1
        exact h1.symm
      exact N.unique_lift (ψ z) w' (triv.W_T_smooth (hψ z hz1 ▸ triv.Φ_mem b hb z hz1))
        (Subtype.ext ((hψ z hz1).trans hνw'.symm))
    have hψ_hol_at : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ z₀ := by
      have hchart : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φN.symm (hinv.symm z₀) :=
        (contMDiffOn_extChartAt_symm (I := 𝓘(ℂ, ℂ)) (x := w₀)).contMDiffAt
          (by rw [hsymm0]; exact (isOpen_extChartAt_target w₀).mem_nhds (mem_extChartAt_target w₀))
      exact (hchart.comp z₀ hinv_hol.contMDiffAt).congr_of_eventuallyEq hψ_eq
    have hψ_surj_at : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀) := by
      have hcomp_id : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gfun w₀ ∘L mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀ =
          ContinuousLinearMap.id ℝ ℂ := by
        have hev : (gfun ∘ ψ) =ᶠ[𝓝 z₀] id :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds hz₀) (fun z hz => by
            simp [gfun, hψ z hz, triv.coord_Φ b hb z hz])
        rw [← mfderiv_comp z₀ (mdifferentiableAt_real_of_hol hg_hol)
          (mdifferentiableAt_real_of_hol hψ_hol_at)]
        simpa [mfderiv_id] using hev.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
      have hinj : Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀ : ℂ →L[ℝ] ℂ) := fun u₁ u₂ h => by
        have h1 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u₁) hcomp_id
        have h2 := congrArg (fun L : ℂ →L[ℝ] ℂ => L u₂) hcomp_id
        simpa using h1.symm.trans ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) gfun w₀) h).trans h2)
      let Lψ : ℂ →ₗ[ℝ] ℂ := (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ z₀ : ℂ →L[ℝ] ℂ).toLinearMap
      exact (LinearMap.injective_iff_surjective (f := Lψ)).mp hinj
    exact ⟨hψ_hol_at, hψ_surj_at⟩
  exact ⟨ψ, hψ, fun z hz => (hhol_at z hz).1.contMDiffWithinAt, fun z hz => (hhol_at z hz).2⟩

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
end
