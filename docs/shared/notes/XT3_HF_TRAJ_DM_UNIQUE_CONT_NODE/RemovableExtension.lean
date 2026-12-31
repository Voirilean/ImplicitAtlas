import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.HurwitzDichotomy

/-!
# Hurwitz Dichotomy, Riemann Removable Singularity, and Global Holomorphic Extension on `N₀`

Combines the tools from `HurwitzDichotomy.lean` to prove:
1. `smooth_limit_const_or_inj_on_punctured`: on any small punctured holomorphic disk `D*` around
   a branch point `a ∈ branchPoints`, the smooth-locus limit `g` is either constant or injective.
2. `riemann_removable_sphere`: any holomorphic map `ball z₀ r \ {z₀} → AN.RiemannSphere` that is
   constant or injective extends holomorphically across `z₀`.
3. `global_holomorphic_extension_N`: constructs a globally holomorphic extension
   `g̃ : (P.obj b₀).val.curve.N → AN.RiemannSphere` agreeing with `f_sm ∘ P.realise b₀ ∘ ν₀` on
   `branchPointsᶜ`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

/-- Compactness-plus-sequence-convergence helper: if `F k w → F₀ w` along every sequence
`(k_m, w_m) → (∞, w)` on a compact set `K ⊆ ℂ`, and an open set `V` contains `F₀ '' K`, then
for all sufficiently large `k`, `F k '' K ⊆ V`. -/
private lemma eventually_forall_mem_open_of_seq {Y : Type*} [TopologicalSpace Y]
    {K : Set ℂ} (hK : IsCompact K) {V : Set Y} (hV : IsOpen V)
    {F : ℕ → ℂ → Y} {F₀ : ℂ → Y}
    (hlim : ∀ (φ : ℕ → ℕ) (w : ℕ → ℂ) (w₀ : ℂ), StrictMono φ → (∀ m, w m ∈ K) →
      Tendsto w atTop (𝓝 w₀) → Tendsto (fun m => F (φ m) (w m)) atTop (𝓝 (F₀ w₀)))
    (hF₀ : ∀ w ∈ K, F₀ w ∈ V) :
    ∀ᶠ k in atTop, ∀ w ∈ K, F k w ∈ V := by
  by_contra hnot
  rw [Filter.not_eventually] at hnot
  have hfreq : ∃ᶠ k in atTop, ∃ w ∈ K, F k w ∉ V := by
    refine hnot.mono fun k hk => ?_
    push_neg at hk
    exact hk
  haveI : FirstCountableTopology ℂ := firstCountableTopology_C
  obtain ⟨φ, hφ_mono, hφ_prop⟩ := Filter.extraction_of_frequently_atTop hfreq
  choose w hwK hwV using hφ_prop
  obtain ⟨w₀, hw₀K, ψ, hψ_mono, hw_lim⟩ := hK.tendsto_subseq hwK
  have hFl := hlim (φ ∘ ψ) (w ∘ ψ) w₀ (hφ_mono.comp hψ_mono) (fun m => hwK (ψ m)) hw_lim
  have hev := hFl.eventually (hV.mem_nhds (hF₀ w₀ hw₀K))
  obtain ⟨m, hm⟩ := hev.exists
  exact hwV (ψ m) hm

/-- Subsequence convergence of `canonicalCrossRatioPt ∘ P.total` inside an isothermal fibre chart. -/
private lemma chart_seq_tendsto {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {p₀ : P.T} (C : IsothermalFibreChart P b₀ p₀)
    {φ : ℕ → ℕ} {w : ℕ → ℂ} {z₀ : ℂ} (hφ : StrictMono φ)
    (hw_r : ∀ m, w m ∈ Metric.ball (0 : ℂ) C.r) (hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) C.r)
    (hwl : Tendsto w atTop (𝓝 z₀)) :
    Tendsto (fun m => canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b (φ m)) (w m)))) atTop
      (𝓝 (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ z₀))))) := by
  have hproj0 : P.F.proj (C.Φ b₀ z₀) = b₀ := C.proj_eq b₀ C.mem_U z₀ hz₀_r
  have hsm0 : C.Φ b₀ z₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
    C.smooth_mem b₀ C.mem_U z₀ hz₀_r
  have hreal_eq : P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ z₀)) = ⟨C.Φ b₀ z₀, hproj0⟩ :=
    Subtype.ext (C.lift_eq b₀ C.mem_U z₀ hz₀_r)
  rw [hreal_eq]
  let z : ℕ → P.T := fun k =>
    @dite _ (∃ m, φ m = k ∧ b k ∈ C.U) (Classical.propDecidable _)
      (fun h1 => C.Φ (b k) (w (Classical.choose h1)))
      (fun _ => @dite _ (b k ∈ C.U) (Classical.propDecidable _)
        (fun _ => C.Φ (b k) z₀)
        (fun _ => P.F.mark t.1.1 (b k)))
  have hz_proj : ∀ k, P.F.proj (z k) = b k := by
    intro k
    dsimp only [z]
    rcases Classical.em (∃ m, φ m = k ∧ b k ∈ C.U) with h1 | h1
    · rw [dif_pos h1]
      exact C.proj_eq (b k) (Classical.choose_spec h1).2 _ (hw_r _)
    · rw [dif_neg h1]
      rcases Classical.em (b k ∈ C.U) with h2 | h2
      · rw [dif_pos h2]; exact C.proj_eq (b k) h2 z₀ hz₀_r
      · rw [dif_neg h2]; exact P.F.mark_section t.1.1 (b k)
  have hz_lim : Tendsto z atTop (𝓝 (C.Φ b₀ z₀)) := by
    rw [_root_.tendsto_nhds]
    intro V hVo hVz
    have hcont : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, z₀) :=
      C.continuousOn_Φ.continuousAt ((C.isOpen_U.prod Metric.isOpen_ball).mem_nhds ⟨C.mem_U, hz₀_r⟩)
    have hpre := hcont.preimage_mem_nhds (hVo.mem_nhds hVz)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hpre
    obtain ⟨VB, hVB, VC, hVC, hVsub⟩ := hpre
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (hwl.eventually hVC)
    have hB_ev : ∀ᶠ k in atTop, b k ∈ VB ∧ b k ∈ C.U :=
      Filter.eventually_and.2 ⟨hb.eventually hVB, hb.eventually (C.isOpen_U.mem_nhds C.mem_U)⟩
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 hB_ev
    filter_upwards [Filter.eventually_ge_atTop (max K (φ M))] with k hk
    have hkK : K ≤ k := le_trans (le_max_left _ _) hk
    have hkM : φ M ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨hbVB, hbU⟩ := hK k hkK
    change z k ∈ V
    dsimp only [z]
    rcases Classical.em (∃ m, φ m = k ∧ b k ∈ C.U) with h1 | h1
    · rw [dif_pos h1]
      have hm_eq : φ (Classical.choose h1) = k := (Classical.choose_spec h1).1
      have hM_le : M ≤ Classical.choose h1 := by
        by_contra hlt
        have hlt' : Classical.choose h1 < M := Nat.lt_of_not_ge hlt
        have : φ (Classical.choose h1) < φ M := hφ hlt'
        exact absurd (hm_eq ▸ this) (Nat.not_lt.2 hkM)
      exact hVsub (Set.mk_mem_prod hbVB (hM (Classical.choose h1) hM_le))
    · rw [dif_neg h1, dif_pos hbU]
      exact hVsub (Set.mk_mem_prod hbVB (mem_of_mem_nhds hVC))
  have hcr := hSm.1 z (C.Φ b₀ z₀) hproj0 hsm0 hz_proj hz_lim
  have hevU : ∀ᶠ m in atTop, b (φ m) ∈ C.U :=
    (hb.comp hφ.tendsto_atTop).eventually (C.isOpen_U.mem_nhds C.mem_U)
  refine (hcr.comp hφ.tendsto_atTop).congr' ?_
  filter_upwards [hevU] with m hmU
  have h1 : ∃ m', φ m' = φ m ∧ b (φ m) ∈ C.U := ⟨m, rfl, hmU⟩
  have hch : Classical.choose h1 = m := hφ.injective (Classical.choose_spec h1).1
  have hz_eq : z (φ m) = C.Φ (b (φ m)) (w m) := by
    dsimp only [z]; rw [dif_pos h1, hch]
  change canonicalCrossRatioPt hEU n hn t (P.total (z (φ m))) = _
  rw [hz_eq]

/-- Local Hurwitz zero-existence and non-vanishing near a zero of a nonconstant smooth-locus limit
in an isothermal fibre chart. -/
private lemma exists_zero_and_nonzero_near_chart
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {a : (P.obj b₀).val.curve.N} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hnb : ∀ w ∈ Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a},
      (chartAt ℂ a).symm w ∉ (P.obj b₀).val.curve.branchPoints)
    (ψ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere)
    (hnc : ¬ ∀ w ∈ Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a},
      ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w)))) = OnePoint.some 0)
    {w₀ : ℂ} (hw₀ : w₀ ∈ Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a})
    (hzero : ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w₀)))) = OnePoint.some 0)
    (C : IsothermalFibreChart P b₀ (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w₀))).val)
    {O : Set P.T} (hO : IsOpen O)
    (hpO : (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w₀))).val ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < C.r ∧
      (∀ᶠ k in atTop, ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, C.Φ (b k) w ∈ O) ∧
      (∀ᶠ k in atTop, ∃ w ∈ Metric.ball (0 : ℂ) ρ,
        ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))) = OnePoint.some 0) ∧
      (∀ᶠ k in atTop, ∃ w ∈ Metric.sphere (0 : ℂ) ρ,
        ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))) ≠ OnePoint.some 0) := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  let e := chartAt ℂ a
  let U : Set ℂ := Metric.ball (e a) r \ {e a}
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  have hU_conn : IsConnected U := isConnected_puncturedBall hr
  let x₀ : (P.obj b₀).val.curve.N := e.symm w₀
  let p₀ : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x₀)).val
  let h : ℂ → AN.RiemannSphere :=
    fun w => ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w))))
  have hh_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h U := by
    intro w hw
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm w := contMDiffAt_chart_symm_c (hball hw.1)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) (e.symm w) :=
      hSm.2.1.contMDiffAt (((P.obj b₀).val.curve.branchPoints_finite.isClosed.isOpen_compl).mem_nhds (hnb w hw))
    exact ((ψ.contMDiff _).comp w (h2.comp w h1)).contMDiffWithinAt
  -- Identify `C.lift b₀ 0 = x₀`.
  have hlift0 : C.lift b₀ 0 = x₀ := by
    have hsm : p₀ ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
      (mem_smoothLocus_iff_not_mem_branchPoints P b₀ x₀).2 (hnb w₀ hw₀)
    have hν : (P.geom.norm b₀).ν (P.norm b₀ (C.lift b₀ 0)) = (P.geom.norm b₀).ν (P.norm b₀ x₀) := by
      rw [← P.descent, ← P.descent]
      apply Subtype.ext
      rw [C.lift_eq b₀ C.mem_U 0 (Metric.mem_ball_self C.hr), C.center]
    have hsm' : ((P.geom.norm b₀).ν (P.norm b₀ (C.lift b₀ 0))).val ∈
        P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
      rw [← P.descent, C.lift_eq b₀ C.mem_U 0 (Metric.mem_ball_self C.hr), C.center]; exact hsm
    exact (P.norm b₀).injective ((P.geom.norm b₀).unique_lift _ _ hsm' hν)
  -- Shrink `r₁ ∈ (0, C.r)` so `C.lift b₀` maps `ball 0 r₁` into `e.symm '' U`, `C.Φ b₀` into `O`,
  -- and `ψ (f_sm ...)` avoids `∞`.
  have heU_open : IsOpen (e.symm '' U) := by
    have heq : e.symm '' U = e.source ∩ e ⁻¹' U := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨e.map_target (hball hw.1), by simpa [e.right_inv (hball hw.1)] using hw⟩
      · rintro ⟨hzs, hzw⟩
        exact ⟨e z, hzw, e.left_inv hzs⟩
    rw [heq]
    exact e.continuousOn_toFun.isOpen_inter_preimage e.open_source hU_open
  have hlift_cont : ContinuousAt (C.lift b₀) 0 :=
    (C.lift_hol b₀ C.mem_U).continuousOn.continuousAt (Metric.ball_mem_nhds 0 C.hr)
  have hΦ0_cont : ContinuousAt (C.Φ b₀) 0 := by
    have h1 := C.continuousOn_Φ.comp (continuous_const.prod_mk continuous_id).continuousOn
      (fun w hw => ⟨C.mem_U, hw⟩)
    exact h1.continuousAt (Metric.ball_mem_nhds 0 C.hr)
  have hcomp_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
      (fun w => ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ w))))) 0 := by
    have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift b₀) 0 :=
      (C.lift_hol b₀ C.mem_U).contMDiffAt (Metric.ball_mem_nhds 0 C.hr)
    have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) (C.lift b₀ 0) :=
      hSm.2.1.contMDiffAt (((P.obj b₀).val.curve.branchPoints_finite.isClosed.isOpen_compl).mem_nhds
        (hlift0 ▸ hnb w₀ hw₀))
    exact (ψ.contMDiff _).comp 0 (h2.comp 0 h1)
  have hmem_nhds : {w : ℂ | w ∈ Metric.ball (0 : ℂ) C.r ∧ C.lift b₀ w ∈ e.symm '' U ∧
      C.Φ b₀ w ∈ O ∧
      ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ w)))) ≠ OnePoint.infty} ∈ 𝓝 (0 : ℂ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) C.hr,
      hlift_cont.preimage_mem_nhds (heU_open.mem_nhds (by rw [hlift0]; exact ⟨w₀, hw₀, rfl⟩)),
      hΦ0_cont.preimage_mem_nhds (hO.mem_nhds (by rw [C.center]; exact hpO)),
      hcomp_cm.continuousAt.preimage_mem_nhds (isOpen_ne_infty.mem_nhds
        (by rw [hlift0, hzero]; exact OnePoint.coe_ne_infty 0))] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨r₁, hr₁, hr₁sub⟩ := Metric.mem_nhds_iff.1 hmem_nhds
  let H : ℂ → ℂ := fun w => AN.RiemannSphere.toC
    (ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ w)))))
  have hH_an : AnalyticAt ℂ H 0 :=
    analyticAt_toC_of_contMDiffAt hcomp_cm (by rw [hlift0, hzero]; exact OnePoint.coe_ne_infty 0)
  have hH0 : H 0 = 0 := by
    show AN.RiemannSphere.toC (ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ 0))))) = 0
    rw [hlift0]
    dsimp only [x₀, e]
    rw [hzero]
    rfl
  -- Show `H` is not locally zero at `0` using open mapping on `e ∘ C.lift b₀` + `identity_principle_sphere_zero`!
  have hH_nz : ¬ H =ᶠ[𝓝 (0 : ℂ)] 0 := by
    intro hH0_ev
    let φ : ℂ → ℂ := fun w => e (C.lift b₀ w)
    have hφ_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω φ 0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift b₀) 0 :=
        (C.lift_hol b₀ C.mem_U).contMDiffAt (Metric.ball_mem_nhds 0 C.hr)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e (C.lift b₀ 0) :=
        contMDiffAt_chart_c (by rw [hlift0]; exact e.map_target (hball hw₀.1))
      exact h2.comp 0 h1
    have hφ_an : AnalyticAt ℂ φ 0 := by
      have hcd : ContDiffWithinAt ℂ ω φ Set.univ 0 := by
        simpa only [Function.comp_def, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
          PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe, Set.range_id] using
          (contMDiffAt_iff.1 hφ_cm).2
      exact (hcd.contDiffAt Filter.univ_mem).analyticAt
    have hφ_nc : ¬ φ =ᶠ[𝓝 (0 : ℂ)] fun _ => φ 0 := by
      intro hconst
      obtain ⟨ρ', hρ', hρ'sub⟩ := Metric.mem_nhds_iff.1 hconst
      set s : ℝ := min r₁ ρ' / 2
      have hs_def : s = min r₁ ρ' / 2 := rfl
      have hs : 0 < s := by positivity
      have hs_r₁ : (s : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        linarith [min_le_left r₁ ρ', hs_def]
      have hs_ρ' : (s : ℂ) ∈ Metric.ball (0 : ℂ) ρ' := by
        simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
        linarith [min_le_right r₁ ρ', hs_def]
      have hφeq : φ (s : ℂ) = φ 0 := hρ'sub hs_ρ'
      obtain ⟨u, huU, hus⟩ := (hr₁sub hs_r₁).2.1
      have hs_src : C.lift b₀ (s : ℂ) ∈ e.source := hus ▸ e.map_target (hball huU.1)
      have h0_src : C.lift b₀ 0 ∈ e.source := hlift0 ▸ e.map_target (hball hw₀.1)
      have hlifteq : C.lift b₀ (s : ℂ) = C.lift b₀ 0 := e.injOn hs_src h0_src hφeq
      have hseq : (s : ℂ) = 0 :=
        C.lift_inj b₀ C.mem_U (hr₁sub hs_r₁).1 (Metric.mem_ball_self C.hr) hlifteq
      exact hs.ne' (Complex.ofReal_eq_zero.1 hseq)
    have hmap : 𝓝 (φ 0) ≤ Filter.map φ (𝓝 0) :=
      (hφ_an.eventually_constant_or_nhds_le_map_nhds).resolve_left hφ_nc
    have hφ0 : φ 0 = w₀ := by
      show e (C.lift b₀ 0) = w₀
      rw [hlift0]; exact e.right_inv (hball hw₀.1)
    have hS_mem : {w : ℂ | w ∈ Metric.ball (0 : ℂ) r₁ ∧ H w = 0} ∈ 𝓝 (0 : ℂ) :=
      Filter.inter_mem (Metric.ball_mem_nhds 0 hr₁) hH0_ev
    have him : φ '' {w : ℂ | w ∈ Metric.ball (0 : ℂ) r₁ ∧ H w = 0} ∈ 𝓝 w₀ :=
      hφ0 ▸ hmap (Filter.image_mem_map hS_mem)
    have hheq : h =ᶠ[𝓝 w₀] fun _ => OnePoint.some 0 := by
      filter_upwards [him] with z hz
      rcases hz with ⟨w, ⟨hw1, hwH⟩, rfl⟩
      obtain ⟨u, huU, hus⟩ := (hr₁sub hw1).2.1
      have hφw : e.symm (φ w) = C.lift b₀ w := by
        simp only [φ, ← hus, e.right_inv (hball huU.1)]
      change ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm (φ w))))) = OnePoint.some 0
      rw [hφw]
      exact riemannSphere_eq_of_toC_eq (hr₁sub hw1).2.2.2 (OnePoint.coe_ne_infty 0) hwH
    exact hnc (identity_principle_sphere_zero hU_open hU_conn hh_hol hw₀ hheq)
  -- Since `H` is analytic at `0`, not identically zero near `0`, `H w ≠ 0` on a small circle `sphere 0 ρ`.
  have hH_ev_nz : ∀ᶠ w in 𝓝[≠] (0 : ℂ), H w ≠ 0 :=
    hH_an.eventually_eq_zero_or_eventually_ne_zero.resolve_left hH_nz
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hH_ev_nz
  obtain ⟨r₂, hr₂, hr₂prop⟩ := hH_ev_nz
  set ρ : ℝ := min (r₁ / 2) (r₂ / 2)
  have hρ_def : ρ = min (r₁ / 2) (r₂ / 2) := rfl
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt_r₁ : 3 * ρ / 2 < r₁ := by linarith [min_le_left (r₁ / 2) (r₂ / 2), hρ_def]
  have hρ_lt_Cr : ρ < C.r := by
    have hmem : (ρ : ℂ) ∈ Metric.ball (0 : ℂ) r₁ := by
      simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos]
      linarith
    have := (hr₁sub hmem).1
    simpa only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ_pos] using this
  have hsph_nz : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, H w ≠ 0 := by
    intro w hw
    have hwn : ‖w‖ = ρ := by simpa [Metric.mem_sphere, dist_zero_right] using hw
    refine hr₂prop ?_ ?_
    · rw [dist_zero_right, hwn]
      linarith [min_le_right (r₁ / 2) (r₂ / 2), hρ_def]
    · intro h0; rw [h0, norm_zero] at hwn; linarith
  -- Minimum of `‖H‖` on the compact circle `sphere 0 ρ`.
  have hH_cont : ContinuousOn H (Metric.closedBall (0 : ℂ) (3 * ρ / 2)) := by
    intro w hw
    have hwb : w ∈ Metric.ball (0 : ℂ) r₁ :=
      Metric.closedBall_subset_ball hρ_lt_r₁ hw
    have hcm_w : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun z => ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ z))))) w := by
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift b₀) w :=
        (C.lift_hol b₀ C.mem_U).contMDiffAt (Metric.isOpen_ball.mem_nhds (hr₁sub hwb).1)
      obtain ⟨u, huU, hus⟩ := (hr₁sub hwb).2.1
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) (C.lift b₀ w) :=
        hSm.2.1.contMDiffAt (((P.obj b₀).val.curve.branchPoints_finite.isClosed.isOpen_compl).mem_nhds
          (hus ▸ hnb u huU))
      exact (ψ.contMDiff _).comp w (h2.comp w h1)
    exact (analyticAt_toC_of_contMDiffAt hcm_w (hr₁sub hwb).2.2.2).continuousAt.continuousWithinAt
  have hsph_sub : Metric.sphere (0 : ℂ) ρ ⊆ Metric.closedBall (0 : ℂ) (3 * ρ / 2) := fun w hw => by
    simp only [Metric.mem_sphere, dist_zero_right] at hw
    simp only [Metric.mem_closedBall, dist_zero_right]; linarith
  have hsph_ne : (Metric.sphere (0 : ℂ) ρ).Nonempty :=
    ⟨(ρ : ℂ), by simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ_pos]⟩
  obtain ⟨w_min, hw_min_mem, hw_min_le⟩ := (isCompact_sphere (0 : ℂ) ρ).exists_isMinOn hsph_ne
    (continuous_norm.comp_continuousOn (hH_cont.mono hsph_sub))
  set δ : ℝ := ‖H w_min‖
  have hδ_pos : 0 < δ := norm_pos_iff.2 (hsph_nz w_min hw_min_mem)
  -- Sequence convergence on `closedBall 0 (3 * ρ / 2)`.
  have hcl_sub_r₁ : Metric.closedBall (0 : ℂ) (3 * ρ / 2) ⊆ Metric.ball (0 : ℂ) r₁ :=
    Metric.closedBall_subset_ball hρ_lt_r₁
  have hΦ_lim : ∀ (φ : ℕ → ℕ) (w : ℕ → ℂ) (z₀ : ℂ), StrictMono φ →
      (∀ m, w m ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2)) →
      Tendsto w atTop (𝓝 z₀) →
      Tendsto (fun m => C.Φ (b (φ m)) (w m)) atTop (𝓝 (C.Φ b₀ z₀)) := by
    intro φ w z₀ hφ hw hwl
    have hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2) :=
      IsClosed.mem_of_tendsto Metric.isClosed_ball hwl (Eventually.of_forall hw)
    have hcont : ContinuousAt (fun q : P.B × ℂ => C.Φ q.1 q.2) (b₀, z₀) :=
      C.continuousOn_Φ.continuousAt ((C.isOpen_U.prod Metric.isOpen_ball).mem_nhds
        ⟨C.mem_U, (hr₁sub (hcl_sub_r₁ hz₀)).1⟩)
    exact hcont.tendsto.comp ((hb.comp hφ.tendsto_atTop).prod_mk_nhds hwl)
  have hψ_lim : ∀ (φ : ℕ → ℕ) (w : ℕ → ℂ) (z₀ : ℂ), StrictMono φ →
      (∀ m, w m ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2)) →
      Tendsto w atTop (𝓝 z₀) →
      Tendsto (fun m => ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b (φ m)) (w m))))) atTop
        (𝓝 (ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ z₀)))))) := by
    intro φ w z₀ hφ hw hwl
    have hz₀ : z₀ ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2) :=
      IsClosed.mem_of_tendsto Metric.isClosed_ball hwl (Eventually.of_forall hw)
    exact (ψ.contMDiff.continuous.tendsto _).comp
      (chart_seq_tendsto hn hb hSm C hφ (fun m => (hr₁sub (hcl_sub_r₁ (hw m))).1)
        (hr₁sub (hcl_sub_r₁ hz₀)).1 hwl)
  -- Apply `eventually_forall_mem_open_of_seq` on `closedBall 0 (3 * ρ / 2)` and `sphere 0 ρ`.
  have hev_O : ∀ᶠ k in atTop, ∀ w ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2), C.Φ (b k) w ∈ O :=
    eventually_forall_mem_open_of_seq (isCompact_closedBall 0 (3 * ρ / 2)) hO hΦ_lim
      (fun w hw => (hr₁sub (hcl_sub_r₁ hw)).2.2.1)
  have hev_ne_inf : ∀ᶠ k in atTop, ∀ w ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2),
      ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))) ≠ OnePoint.infty :=
    eventually_forall_mem_open_of_seq (isCompact_closedBall 0 (3 * ρ / 2)) isOpen_ne_infty
      hψ_lim (fun w hw => (hr₁sub (hcl_sub_r₁ hw)).2.2.2)
  have hev_sph : ∀ᶠ k in atTop, ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
      2 * δ / 3 < ‖AN.RiemannSphere.toC (ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))))‖ := by
    let V : Set AN.RiemannSphere :=
      {y | y ≠ OnePoint.infty ∧ 2 * δ / 3 < ‖AN.RiemannSphere.toC y‖}
    have hV : IsOpen V := by
      have heq : V = AN.RiemannSphere.chart0.source ∩
          AN.RiemannSphere.chart0 ⁻¹' {z : ℂ | 2 * δ / 3 < ‖z‖} := by
        ext y; simp [V, AN.RiemannSphere.mem_chart0_source, AN.RiemannSphere.chart0_apply]
      rw [heq]
      exact AN.RiemannSphere.chart0.continuousOn_toFun.isOpen_inter_preimage
        AN.RiemannSphere.chart0.open_source (isOpen_lt continuous_const continuous_norm)
    have hF₀ : ∀ w ∈ Metric.sphere (0 : ℂ) ρ,
        ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (C.lift b₀ w)))) ∈ V := fun w hw =>
      ⟨(hr₁sub (hcl_sub_r₁ (hsph_sub hw))).2.2.2, by
        have hle : δ ≤ ‖H w‖ := hw_min_le hw
        change 2 * δ / 3 < ‖H w‖
        linarith⟩
    have h := eventually_forall_mem_open_of_seq (F := fun k w =>
        ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))))
      (isCompact_sphere 0 ρ) hV
      (fun φ w z₀ hφ hw hwl => hψ_lim φ w z₀ hφ (fun m => hsph_sub (hw m)) hwl) hF₀
    exact h.mono fun k hk w hw => (hk w hw).2
  have hev_0 : ∀ᶠ k in atTop,
      ‖AN.RiemannSphere.toC (ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) 0))))‖ < δ / 3 := by
    have h0_lim := hψ_lim id (fun _ => 0) 0 strictMono_id
      (fun _ => Metric.mem_closedBall_self (by positivity)) tendsto_const_nhds
    have htoC : ContinuousAt AN.RiemannSphere.toC (OnePoint.some 0) :=
      AN.RiemannSphere.chart0.continuousOn.continuousAt
        (AN.RiemannSphere.chart0.open_source.mem_nhds
          ((AN.RiemannSphere.mem_chart0_source _).2 (OnePoint.coe_ne_infty 0)))
    have hlim' : Tendsto (fun k =>
        ‖AN.RiemannSphere.toC (ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) 0))))‖)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun k =>
          ‖AN.RiemannSphere.toC (ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) 0))))‖)
          atTop (𝓝 ‖AN.RiemannSphere.toC (OnePoint.some 0)‖) :=
        (continuous_norm.continuousAt.comp htoC).tendsto.comp
          (by rw [hlift0, hzero] at h0_lim; exact h0_lim)
      rw [AN.RiemannSphere.toC_coe, norm_zero] at h1
      exact h1
    exact hlim'.eventually (gt_mem_nhds (by positivity))
  refine ⟨ρ, hρ_pos, hρ_lt_Cr, ?_, ?_, ?_⟩
  · filter_upwards [hev_O] with k hk w hw
    exact hk w (Metric.closedBall_subset_closedBall (by linarith) hw)
  · filter_upwards [hb.eventually (C.isOpen_U.mem_nhds C.mem_U), hev_ne_inf, hev_sph, hev_0] with
      k hbU hne_inf hsph h0
    let Hk : ℂ → ℂ := fun w => AN.RiemannSphere.toC
      (ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) w))))
    have hHk_diff : DifferentiableOn ℂ Hk (Metric.ball (0 : ℂ) (3 * ρ / 2)) := by
      intro w hw
      have hw_cl : w ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2) := Metric.ball_subset_closedBall hw
      have hw_r : w ∈ Metric.ball (0 : ℂ) C.r := (hr₁sub (hcl_sub_r₁ hw_cl)).1
      -- On `ball 0 C.r`, `canonicalCrossRatioPt (P.total (C.Φ (b k) z)) = canonicalThreeMarkMap (ν (C.lift (b k) z))`.
      have hev_eq : (fun z => ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) z)))) =ᶠ[𝓝 w]
          (fun z => ψ (canonicalThreeMarkMap hEU hn (P.obj (b k)) t
            ((P.obj (b k)).val.curve.ν (C.lift (b k) z)))) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hw_r] with z hz
        rw [← C.lift_eq (b k) hbU z hz, canonicalCrossRatioPt_total_realise]
      have hcm_rhs : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => ψ (canonicalThreeMarkMap hEU hn (P.obj (b k)) t
            ((P.obj (b k)).val.curve.ν (C.lift (b k) z)))) w := by
        have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (C.lift (b k)) w :=
          (C.lift_hol (b k) hbU).contMDiffAt (Metric.isOpen_ball.mem_nhds hw_r)
        have h2 := (canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t).2.1
        exact (ψ.contMDiff _).comp w ((h2 (C.lift (b k) w)).comp w h1)
      have hcm_lhs : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun z => ψ (canonicalCrossRatioPt hEU n hn t (P.total (C.Φ (b k) z)))) w :=
        hcm_rhs.congr_of_eventuallyEq hev_eq
      exact (analyticAt_toC_of_contMDiffAt hcm_lhs (hne_inf w hw_cl)).differentiableAt.differentiableWithinAt
    have hHk_dc : DiffContOnCl ℂ Hk (Metric.ball (0 : ℂ) ρ) := by
      have hsub1 : Metric.ball (0 : ℂ) ρ ⊆ Metric.ball (0 : ℂ) (3 * ρ / 2) :=
        Metric.ball_subset_ball (by linarith)
      have hsub2 : closure (Metric.ball (0 : ℂ) ρ) ⊆ Metric.ball (0 : ℂ) (3 * ρ / 2) := by
        rw [closure_ball 0 hρ_pos.ne']
        exact Metric.closedBall_subset_ball (by linarith)
      exact ⟨hHk_diff.mono hsub1, (hHk_diff.continuousOn).mono hsub2⟩
    obtain ⟨w, hw_ball, hw_zero⟩ := maxModulus_exists_zero hρ_pos hδ_pos hHk_dc h0 hsph
    refine ⟨w, hw_ball, ?_⟩
    have hw_cl : w ∈ Metric.closedBall (0 : ℂ) (3 * ρ / 2) :=
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hw_ball)
    exact riemannSphere_eq_of_toC_eq (hne_inf w hw_cl) (OnePoint.coe_ne_infty 0) hw_zero
  · filter_upwards [hev_sph] with k hsph
    refine ⟨(ρ : ℂ), by simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ_pos], ?_⟩
    intro heq
    have hgt := hsph (ρ : ℂ) (by simp [Metric.mem_sphere, dist_zero_right, abs_of_pos hρ_pos])
    rw [heq] at hgt
    simp only [AN.RiemannSphere.toC_coe, norm_zero] at hgt
    linarith

/-- **Hurwitz injectivity/constancy dichotomy on a punctured disk**: around any branch point
`a ∈ branchPoints`, on a small punctured chart disk `U = ball (chartAt ℂ a a) r \ {chartAt ℂ a a}`
avoiding all branch points, the smooth-locus limit is either constant or injective. -/
theorem smooth_limit_const_or_inj_on_punctured (hIso : IsothermalFibreChartsStep)
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm)
    {a : (P.obj b₀).val.curve.N} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball (chartAt ℂ a a) r ⊆ (chartAt ℂ a).target)
    (hnb : ∀ w ∈ Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a},
      (chartAt ℂ a).symm w ∉ (P.obj b₀).val.curve.branchPoints) :
    (∃ c : AN.RiemannSphere, ∀ w ∈ Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a},
      f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w))) = c) ∨
    Set.InjOn (fun w => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν ((chartAt ℂ a).symm w))))
      (Metric.ball (chartAt ℂ a a) r \ {chartAt ℂ a a}) := by
  letI := P.geom.total_hausdorff
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  classical
  let e := chartAt ℂ a
  let U : Set ℂ := Metric.ball (e a) r \ {e a}
  rcases Classical.em (∃ c : AN.RiemannSphere, ∀ w ∈ U,
      f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w))) = c) with hconst | hconst
  · exact Or.inl hconst
  · right
    intro w₁ hw₁ w₂ hw₂ hfeq
    by_contra hwne
    set c : AN.RiemannSphere := f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w₁)))
    let ψ := sphereToZero c
    have hnc : ¬ ∀ w ∈ U, ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w)))) = OnePoint.some 0 := by
      intro hall
      refine hconst ⟨c, fun w hw => ?_⟩
      exact ψ.injective ((hall w hw).trans (sphereToZero_self c).symm)
    have hz1 : ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w₁)))) = OnePoint.some 0 :=
      sphereToZero_self c
    have hz2 : ψ (f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w₂)))) = OnePoint.some 0 := by
      dsimp only at hfeq
      rw [← hfeq]; exact sphereToZero_self c
    set x₁ : (P.obj b₀).val.curve.N := e.symm w₁
    set x₂ : (P.obj b₀).val.curve.N := e.symm w₂
    set p₁ : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x₁)).val
    set p₂ : P.T := (P.realise b₀ ((P.obj b₀).val.curve.ν x₂)).val
    have hp12 : p₁ ≠ p₂ := by
      intro heq
      have hν : (P.obj b₀).val.curve.ν x₁ = (P.obj b₀).val.curve.ν x₂ :=
        (P.realise b₀).injective (Subtype.ext heq)
      have hx12 : x₁ = x₂ := by
        by_contra hne
        exact hnb w₁ hw₁ ⟨x₂, hne, hν⟩
      have : w₁ = w₂ := by
        have := congrArg e hx12
        rwa [e.right_inv (hball hw₁.1), e.right_inv (hball hw₂.1)] at this
      exact hwne this
    obtain ⟨O₁, O₂, hO₁, hO₂, hp₁O, hp₂O, hOdisj⟩ := t2_separation hp12
    have hsm1 := (mem_smoothLocus_iff_not_mem_branchPoints P b₀ x₁).2 (hnb w₁ hw₁)
    have hsm2 := (mem_smoothLocus_iff_not_mem_branchPoints P b₀ x₂).2 (hnb w₂ hw₂)
    let C₁ := Classical.choice (hIso n hn P b₀ p₁ (P.realise b₀ _).property hsm1)
    let C₂ := Classical.choice (hIso n hn P b₀ p₂ (P.realise b₀ _).property hsm2)
    obtain ⟨ρ₁, hρ₁, hρ₁_lt, hO₁_ev, hz₁_ev, hnz₁_ev⟩ :=
      exists_zero_and_nonzero_near_chart hn hb hSm hr hball hnb ψ hnc hw₁ hz1 C₁ hO₁ hp₁O
    obtain ⟨ρ₂, hρ₂, hρ₂_lt, hO₂_ev, hz₂_ev, _⟩ :=
      exists_zero_and_nonzero_near_chart hn hb hSm hr hball hnb ψ hnc hw₂ hz2 C₂ hO₂ hp₂O
    -- Connect `w₁` to `w₂` by a path inside `U`, then apply `same_component_along_path`!
    obtain ⟨p_path, hp_in⟩ := (isPathConnected_puncturedBall hr).joinedIn w₁ hw₁ w₂ hw₂
    let γ : ℝ → (P.obj b₀).val.curve.N := fun s => e.symm (p_path.extend s)
    have hγ_cont : ContinuousOn γ (Set.Icc 0 1) := by
      refine e.continuousOn_symm.comp p_path.continuous_extend.continuousOn fun s hs => ?_
      have hmem : p_path.extend s = p_path ⟨s, hs⟩ := Path.extend_extends p_path hs
      rw [hmem]
      exact hball (hp_in ⟨s, hs⟩).1
    have hγ_nb : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ (P.obj b₀).val.curve.branchPoints := by
      intro s hs
      have hmem : p_path.extend s = p_path ⟨s, hs⟩ := Path.extend_extends p_path hs
      simp only [γ, hmem]
      exact hnb _ (hp_in ⟨s, hs⟩)
    have hγ0 : γ 0 = x₁ := by
      change e.symm (p_path.extend 0) = e.symm w₁
      rw [Path.extend_zero]
    have hγ1 : γ 1 = x₂ := by
      change e.symm (p_path.extend 1) = e.symm w₂
      rw [Path.extend_one]
    have hsame := same_component_along_path hIso hn P b₀ hb hγ_cont hγ_nb C₁ C₂
      (by rw [hγ0]; exact C₁.mem_W) (by rw [hγ1]; exact C₂.mem_W)
    -- Combine all eventual properties at a single large `k` and contradict `IsThreeMarkMap`!
    have hcomb := hsame.and (hO₁_ev.and (hO₂_ev.and (hz₁_ev.and (hz₂_ev.and hnz₁_ev))))
    obtain ⟨k, ⟨hbU₁, hbU₂, hcomp⟩, hkO₁, hkO₂, ⟨u₁, hu₁, hzu₁⟩, ⟨u₂, hu₂, hzu₂⟩, ⟨us, hus, hnzs⟩⟩ :=
      hcomb.exists
    have hu₁_r : u₁ ∈ Metric.ball (0 : ℂ) C₁.r := Metric.ball_subset_ball hρ₁_lt.le hu₁
    have hu₂_r : u₂ ∈ Metric.ball (0 : ℂ) C₂.r := Metric.ball_subset_ball hρ₂_lt.le hu₂
    have hus_r : us ∈ Metric.ball (0 : ℂ) C₁.r := by
      simp only [Metric.mem_sphere, dist_zero_right] at hus
      simp only [Metric.mem_ball, dist_zero_right, hus]; exact hρ₁_lt
    have hsame12 : ConnectedComponents.mk (C₁.lift (b k) u₁) =
        ConnectedComponents.mk (C₂.lift (b k) u₂) := hcomp u₁ hu₁_r u₂ hu₂_r
    have hsame1s : ConnectedComponents.mk (C₁.lift (b k) u₁) =
        ConnectedComponents.mk (C₁.lift (b k) us) :=
      hsame12.trans (hcomp us hus_r u₂ hu₂_r).symm
    have hne12 : C₁.lift (b k) u₁ ≠ C₂.lift (b k) u₂ := by
      intro heq
      have hO1m : C₁.Φ (b k) u₁ ∈ O₁ := hkO₁ u₁ (Metric.ball_subset_closedBall hu₁)
      have hO2m : C₂.Φ (b k) u₂ ∈ O₂ := hkO₂ u₂ (Metric.ball_subset_closedBall hu₂)
      have hΦeq : C₁.Φ (b k) u₁ = C₂.Φ (b k) u₂ := by
        rw [← C₁.lift_eq (b k) hbU₁ u₁ hu₁_r, ← C₂.lift_eq (b k) hbU₂ u₂ hu₂_r, heq]
      exact Set.disjoint_left.1 hOdisj hO1m (hΦeq ▸ hO2m)
    -- Evaluate `canonicalThreeMarkMap` on `C₁.lift (b k) u₁`, `C₂.lift (b k) u₂`, and `C₁.lift (b k) us`.
    have heval : ∀ {p : P.T} (Ch : IsothermalFibreChart P b₀ p) (hbU : b k ∈ Ch.U) (u : ℂ)
        (hu : u ∈ Metric.ball (0 : ℂ) Ch.r),
        canonicalThreeMarkMap hEU hn (P.obj (b k)) t ((P.obj (b k)).val.curve.ν (Ch.lift (b k) u)) =
          canonicalCrossRatioPt hEU n hn t (P.total (Ch.Φ (b k) u)) := fun Ch hbU u hu => by
      rw [← Ch.lift_eq (b k) hbU u hu, canonicalCrossRatioPt_total_realise]
    have hval12 : canonicalThreeMarkMap hEU hn (P.obj (b k)) t
          ((P.obj (b k)).val.curve.ν (C₁.lift (b k) u₁)) =
        canonicalThreeMarkMap hEU hn (P.obj (b k)) t
          ((P.obj (b k)).val.curve.ν (C₂.lift (b k) u₂)) := by
      rw [heval C₁ hbU₁ u₁ hu₁_r, heval C₂ hbU₂ u₂ hu₂_r]
      exact ψ.injective (hzu₁.trans hzu₂.symm)
    obtain ⟨K, ⟨hinjK, hconstK⟩, _⟩ := (canonicalThreeMarkMap_spec hEU hn (P.obj (b k)) t).2.2.2.2.2
    have hneK : ConnectedComponents.mk (C₁.lift (b k) u₁) ≠ K := by
      intro hK
      exact hne12 (hinjK hK (hsame12.symm.trans hK) hval12)
    have hval1s := hconstK (ConnectedComponents.mk (C₁.lift (b k) u₁)) hneK
      (C₁.lift (b k) u₁) (C₁.lift (b k) us) rfl hsame1s.symm
    rw [heval C₁ hbU₁ u₁ hu₁_r, heval C₁ hbU₁ us hus_r] at hval1s
    exact hnzs (hval1s ▸ hzu₁)

/-- **Riemann removable singularity into `AN.RiemannSphere`**: a holomorphic map on a punctured
disk `ball z₀ r \ {z₀}` into `AN.RiemannSphere` that is either constant or injective extends
holomorphically across `z₀`. -/
theorem riemann_removable_sphere {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    {h : ℂ → AN.RiemannSphere}
    (hh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (Metric.ball z₀ r \ {z₀}))
    (hdic : (∃ c, ∀ w ∈ Metric.ball z₀ r \ {z₀}, h w = c) ∨
      Set.InjOn h (Metric.ball z₀ r \ {z₀})) :
    ∃ v : AN.RiemannSphere, ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Function.update h z₀ v) z₀ := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  let U : Set ℂ := Metric.ball z₀ r \ {z₀}
  have hU_open : IsOpen U := Metric.isOpen_ball.sdiff isClosed_singleton
  rcases hdic with ⟨c, hc⟩ | hinj
  · refine ⟨c, (contMDiffAt_const (c := c)).congr_of_eventuallyEq ?_⟩
    filter_upwards [Metric.ball_mem_nhds z₀ hr] with w hw
    by_cases hweq : w = z₀
    · subst hweq; simp
    · rw [Function.update_of_ne hweq]; exact hc w ⟨hw, hweq⟩
  · -- Pick `w₀ = z₀ + 3r/4 ∈ U`. Open mapping around `w₀` forces `h '' (ball z₀ (r/2) \ {z₀})`
    -- to omit a neighborhood of `h w₀`; compose with `sphereToInfty (h w₀)` to get a bounded
    -- holomorphic map on `ball z₀ (r/2) \ {z₀}` and apply Mathlib's Riemann removable singularity!
    have hr34 : (0 : ℝ) < 3 * r / 4 := by positivity
    set w₀ : ℂ := z₀ + ((3 * r / 4 : ℝ) : ℂ)
    have hw0z : ‖w₀ - z₀‖ = 3 * r / 4 := by
      simp only [w₀, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr34]
    have hw₀ : w₀ ∈ U := by
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm, hw0z]; linarith, fun heq => ?_⟩
      rw [heq, sub_self, norm_zero] at hw0z; linarith
    let ψ := sphereToZero (h w₀)
    have hψ_cm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (ψ ∘ h) w₀ :=
      (ψ.contMDiff (h w₀)).comp w₀ (hh.contMDiffAt (hU_open.mem_nhds hw₀))
    have hψ_ne0 : ψ (h w₀) ≠ OnePoint.infty := by
      rw [sphereToZero_self]; exact OnePoint.coe_ne_infty 0
    -- Shrink `ε ∈ (0, r / 4)` so `ball w₀ ε ⊆ U` and `ψ (h w) ≠ ∞` on `ball w₀ ε`.
    have hmem_w₀ : {w : ℂ | w ∈ Metric.ball w₀ (r / 4) ∧ ψ (h w) ≠ OnePoint.infty} ∈ 𝓝 w₀ :=
      Filter.inter_mem (Metric.ball_mem_nhds w₀ (by positivity))
        (hψ_cm.continuousAt.preimage_mem_nhds (isOpen_ne_infty.mem_nhds hψ_ne0))
    obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.1 hmem_w₀
    have hε_in_U : Metric.ball w₀ ε ⊆ U := by
      intro w hw
      have hw4 : ‖w - w₀‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using (hεsub hw).1
      have hdist : ‖w - z₀‖ ≤ ‖w - w₀‖ + ‖w₀ - z₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (w - w₀) (w₀ - z₀)
      have hdist_lo : ‖w₀ - z₀‖ - ‖w - w₀‖ ≤ ‖w - z₀‖ := by
        have := norm_sub_norm_le (w₀ - z₀) (w₀ - w)
        rw [norm_sub_rev w₀ w] at this
        have heq : (w₀ - z₀) - (w₀ - w) = w - z₀ := by ring
        rw [heq] at this; exact this
      refine ⟨by rw [Metric.mem_ball, dist_eq_norm]; linarith, fun heq => ?_⟩
      subst heq; rw [sub_self, norm_zero] at hdist_lo; linarith
    have hψ_an : AnalyticAt ℂ (AN.RiemannSphere.toC ∘ ψ ∘ h) w₀ :=
      analyticAt_toC_of_contMDiffAt hψ_cm hψ_ne0
    have hψ_nc : ¬ (AN.RiemannSphere.toC ∘ ψ ∘ h) =ᶠ[𝓝 w₀] fun _ => (AN.RiemannSphere.toC ∘ ψ ∘ h) w₀ := by
      intro hconst
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1 hconst
      set s : ℝ := min ε ρ / 2
      have hs_def : s = min ε ρ / 2 := rfl
      have hs : 0 < s := by positivity
      set w₁ : ℂ := w₀ + (s : ℂ)
      have hw₁_ε : w₁ ∈ Metric.ball w₀ ε := by
        simp only [Metric.mem_ball, dist_eq_norm, w₁, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        linarith [min_le_left ε ρ, hs_def]
      have hw₁_ρ : w₁ ∈ Metric.ball w₀ ρ := by
        simp only [Metric.mem_ball, dist_eq_norm, w₁, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs]
        linarith [min_le_right ε ρ, hs_def]
      have hteq : AN.RiemannSphere.toC (ψ (h w₁)) = AN.RiemannSphere.toC (ψ (h w₀)) := hρsub hw₁_ρ
      have hψeq : ψ (h w₁) = ψ (h w₀) :=
        riemannSphere_eq_of_toC_eq (hεsub hw₁_ε).2 hψ_ne0 hteq
      have hw10 : w₁ = w₀ := hinj (hε_in_U hw₁_ε) hw₀ (ψ.injective hψeq)
      have : (s : ℂ) = 0 := by simpa [w₁] using sub_eq_zero.2 hw10
      exact hs.ne' (Complex.ofReal_eq_zero.1 this)
    have hmap : 𝓝 (0 : ℂ) ≤ Filter.map (AN.RiemannSphere.toC ∘ ψ ∘ h) (𝓝 w₀) := by
      have h0 : (AN.RiemannSphere.toC ∘ ψ ∘ h) w₀ = 0 := by
        show AN.RiemannSphere.toC (ψ (h w₀)) = 0
        rw [sphereToZero_self]; rfl
      rw [← h0]
      exact (hψ_an.eventually_constant_or_nhds_le_map_nhds).resolve_left hψ_nc
    obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.1
      (hmap (Filter.image_mem_map (Metric.ball_mem_nhds w₀ hε)))
    -- Every `w ∈ ball z₀ (r / 2) \ {z₀}` is disjoint from `ball w₀ ε`, so `ψ (h w)` avoids `OnePoint.some '' ball 0 δ`.
    let φ := sphereToInfty (h w₀)
    have hφ_def : ∀ y, φ y = invDiffeo (ψ y) := fun _ => rfl
    have hball_half_disj : ∀ w ∈ Metric.ball z₀ (r / 2) \ {z₀},
        φ (h w) ≠ OnePoint.infty ∧ ‖AN.RiemannSphere.toC (φ (h w))‖ ≤ δ⁻¹ := by
      intro w hw
      have hwU : w ∈ U := ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩
      have hnot_ball : ∀ z ∈ Metric.ball (0 : ℂ) δ, ψ (h w) ≠ OnePoint.some z := by
        intro z hz heq
        obtain ⟨w', hw'ε, hw'z⟩ := hδsub hz
        have hψw' : ψ (h w') = OnePoint.some z :=
          riemannSphere_eq_of_toC_eq (hεsub hw'ε).2 (OnePoint.coe_ne_infty z) hw'z
        have hww' : w = w' := hinj hwU (hε_in_U hw'ε) (ψ.injective (heq.trans hψw'.symm))
        subst hww'
        have h1 : ‖w - z₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw.1
        have h2 : ‖w - w₀‖ < r / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using (hεsub hw'ε).1
        have htri : ‖w₀ - z₀‖ ≤ ‖w₀ - w‖ + ‖w - z₀‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (w₀ - w) (w - z₀)
        rw [norm_sub_rev w₀ w] at htri
        linarith
      cases hψw : ψ (h w) with
      | none =>
        have hφw : φ (h w) = OnePoint.some 0 := by
          rw [hφ_def, hψw]; exact invDiffeo_infty
        rw [hφw]
        exact ⟨OnePoint.coe_ne_infty 0, by simp [inv_nonneg.2 hδ.le]⟩
      | some u =>
        have hu_ne : u ≠ 0 := by
          intro h0; subst h0; exact hnot_ball 0 (Metric.mem_ball_self hδ) hψw
        have hu_ge : δ ≤ ‖u‖ := by
          by_contra hlt; push_neg at hlt
          exact hnot_ball u (by simpa [Metric.mem_ball, dist_zero_right] using hlt) hψw
        have hφw : φ (h w) = OnePoint.some u⁻¹ := by
          rw [hφ_def, hψw, invDiffeo_apply]; change AN.RiemannSphere.inv (OnePoint.some u) = _
          rw [AN.RiemannSphere.inv_coe, if_neg hu_ne]
        rw [hφw]
        refine ⟨OnePoint.coe_ne_infty _, ?_⟩
        simp only [AN.RiemannSphere.toC_coe, norm_inv]
        exact inv_anti₀ hδ hu_ge
    -- Now `F w := toC (φ (h w))` is holomorphic and bounded on `ball z₀ (r / 2) \ {z₀}`!
    let F : ℂ → ℂ := fun w => AN.RiemannSphere.toC (φ (h w))
    have hF_diff : DifferentiableOn ℂ F (Metric.ball z₀ (r / 2) \ {z₀}) := by
      intro w hw
      have hwU : w ∈ U := ⟨Metric.ball_subset_ball (by linarith) hw.1, hw.2⟩
      have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (φ ∘ h) w :=
        (φ.contMDiff (h w)).comp w (hh.contMDiffAt (hU_open.mem_nhds hwU))
      exact (analyticAt_toC_of_contMDiffAt hcm (hball_half_disj w hw).1).differentiableAt.differentiableWithinAt
    have hF_littleo : (fun w => F w - F z₀) =o[𝓝[≠] z₀] (fun w => (w - z₀)⁻¹) := by
      rw [Asymptotics.isLittleO_iff]
      intro c hc
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      set M : ℝ := δ⁻¹ + ‖F z₀‖ + 1
      have hM_def : M = δ⁻¹ + ‖F z₀‖ + 1 := rfl
      have hM_pos : 0 < M := by positivity
      refine ⟨min (r / 2) (c / M), by positivity, fun w hw hne => ?_⟩
      have hwh : w ∈ Metric.ball z₀ (r / 2) \ {z₀} :=
        ⟨Metric.mem_ball.2 (lt_of_lt_of_le hw (min_le_left _ _)), hne⟩
      have hbd := (hball_half_disj w hwh).2
      have hwn_pos : 0 < ‖w - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have hwn_lt : ‖w - z₀‖ < c / M := by
        rw [← dist_eq_norm]; exact lt_of_lt_of_le hw (min_le_right _ _)
      have hFsub : ‖F w - F z₀‖ ≤ M := by
        have hbd' : ‖F w‖ ≤ δ⁻¹ := hbd
        have hle : ‖F w‖ + ‖F z₀‖ ≤ δ⁻¹ + ‖F z₀‖ + 1 := by linarith [hbd']
        exact (norm_sub_le (F w) (F z₀)).trans hle
      rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ hwn_pos]
      have h1 : M * ‖w - z₀‖ < c := by
        rw [mul_comm]; exact (lt_div_iff₀ hM_pos).1 hwn_lt
      exact (mul_le_mul_of_nonneg_right hFsub hwn_pos.le).trans h1.le
    have hF_ext_diff : DifferentiableOn ℂ (Function.update F z₀ (limUnder (𝓝[≠] z₀) F))
        (Metric.ball z₀ (r / 2)) :=
      Complex.differentiableOn_update_limUnder_of_isLittleO (Metric.ball_mem_nhds z₀ (by positivity))
        hF_diff hF_littleo
    have hF_ext_an : AnalyticAt ℂ (Function.update F z₀ (limUnder (𝓝[≠] z₀) F)) z₀ :=
      hF_ext_diff.analyticAt (Metric.ball_mem_nhds z₀ (by positivity))
    set L : ℂ := limUnder (𝓝[≠] z₀) F
    refine ⟨φ.symm (OnePoint.some L), ?_⟩
    have hcm1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun w => φ.symm (OnePoint.some (Function.update F z₀ L w))) z₀ :=
      (φ.symm.contMDiff _).comp z₀ (contMDiffAt_coe_of_analyticAt hF_ext_an)
    refine hcm1.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds z₀ (by positivity : (0 : ℝ) < r / 2)] with w hw
    by_cases hweq : w = z₀
    · subst hweq; simp
    · rw [Function.update_of_ne hweq, Function.update_of_ne hweq]
      have hne := (hball_half_disj w ⟨hw, hweq⟩).1
      have h1 : OnePoint.some (F w) = φ (h w) :=
        riemannSphere_eq_of_toC_eq (OnePoint.coe_ne_infty _) hne rfl
      rw [h1, φ.symm_apply_apply]

/-- **Global holomorphic extension to `N₀`**: given `IsothermalFibreChartsStep` and
`SmoothLocusLimit`, extends `x ↦ f_sm (P.realise b₀ (ν₀ x))` from `branchPointsᶜ` across all
branch points to a globally holomorphic map `g̃ : (P.obj b₀).val.curve.N → AN.RiemannSphere`. -/
theorem global_holomorphic_extension_N (hIso : IsothermalFibreChartsStep)
    {hEU : ThreeMarkMapExistsUnique} {n : ℕ} (hn : 3 ≤ n)
    {P : DM.CurvePatch 0 n} {t : MarkTriple n} {b₀ : P.B} {b : ℕ → P.B}
    (hb : Tendsto b atTop (𝓝 b₀)) {f_sm : P.F.fibre b₀ → AN.RiemannSphere}
    (hSm : SmoothLocusLimit hEU n hn P t b₀ b f_sm) :
    ∃ g : (P.obj b₀).val.curve.N → AN.RiemannSphere,
      ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g ∧
      ∀ x : (P.obj b₀).val.curve.N, x ∉ (P.obj b₀).val.curve.branchPoints →
        g x = f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x)) := by
  classical
  -- At every branch point `a ∈ branchPoints`, construct a local holomorphic extension value `v a`.
  have hloc : ∀ a ∈ (P.obj b₀).val.curve.branchPoints,
      ∃ v : AN.RiemannSphere,
        ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (Function.update (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) a v) a := by
    intro a _
    haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
    let e := chartAt ℂ a
    have has : a ∈ e.source := mem_chart_source ℂ a
    have hat : e a ∈ e.target := e.map_source has
    have hother_closed : IsClosed ((P.obj b₀).val.curve.branchPoints \ {a}) :=
      ((P.obj b₀).val.curve.branchPoints_finite.subset Set.diff_subset).isClosed
    have hsymm_cont : ContinuousAt e.symm (e a) :=
      e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hat)
    have hmem : {w : ℂ | w ∈ e.target ∧ e.symm w ∉ (P.obj b₀).val.curve.branchPoints \ {a}} ∈ 𝓝 (e a) :=
      Filter.inter_mem (e.open_target.mem_nhds hat)
        (hsymm_cont.preimage_mem_nhds (hother_closed.isOpen_compl.mem_nhds
          (by rw [e.left_inv has]; exact fun h => h.2 rfl)))
    obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hmem
    have hball : Metric.ball (e a) r ⊆ e.target := fun w hw => (hrsub hw).1
    have hnb : ∀ w ∈ Metric.ball (e a) r \ {e a}, e.symm w ∉ (P.obj b₀).val.curve.branchPoints := by
      intro w ⟨hwb, hwne⟩ hbp
      have hne_a : e.symm w ≠ a := by
        intro heq
        apply hwne
        have := congrArg e heq
        rwa [e.right_inv (hball hwb)] at this
      exact (hrsub hwb).2 ⟨hbp, hne_a⟩
    let h : ℂ → AN.RiemannSphere :=
      fun w => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν (e.symm w)))
    have hh_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h (Metric.ball (e a) r \ {e a}) := by
      intro w hw
      have h1 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω e.symm w := contMDiffAt_chart_symm_c (hball hw.1)
      have h2 : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
          (fun x => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))) (e.symm w) :=
        hSm.2.1.contMDiffAt (((P.obj b₀).val.curve.branchPoints_finite.isClosed.isOpen_compl).mem_nhds (hnb w hw))
      exact (h2.comp w h1).contMDiffWithinAt
    have hdic := smooth_limit_const_or_inj_on_punctured hIso hn hb hSm hr hball hnb
    obtain ⟨v, hv⟩ := riemann_removable_sphere hr hh_hol hdic
    refine ⟨v, ?_⟩
    have hcomp : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω (Function.update h (e a) v ∘ e) a :=
      hv.comp a (contMDiffAt_chart_c has)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds has] with x hx
    by_cases hxa : x = a
    · subst hxa; simp
    · have hex : e x ≠ e a := fun heq => hxa (e.injOn hx has heq)
      simp only [Function.comp_apply, Function.update_of_ne hxa, Function.update_of_ne hex, h,
        e.left_inv hx]
  let g : (P.obj b₀).val.curve.N → AN.RiemannSphere := fun x =>
    if hx : x ∈ (P.obj b₀).val.curve.branchPoints then
      Classical.choose (hloc x hx)
    else
      f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν x))
  refine ⟨g, fun x => ?_, fun x hx => by simp [g, hx]⟩
  by_cases hx : x ∈ (P.obj b₀).val.curve.branchPoints
  · have hother_closed : IsClosed ((P.obj b₀).val.curve.branchPoints \ {x}) :=
      ((P.obj b₀).val.curve.branchPoints_finite.subset Set.diff_subset).isClosed
    have hcm := Classical.choose_spec (hloc x hx)
    refine hcm.congr_of_eventuallyEq ?_
    filter_upwards [hother_closed.isOpen_compl.mem_nhds (fun h => h.2 rfl)] with y hy
    by_cases hyx : y = x
    · subst hyx; simp [g, hx]
    · have hyn : y ∉ (P.obj b₀).val.curve.branchPoints := fun hbp => hy ⟨hbp, hyx⟩
      simp [g, hyn, Function.update_of_ne hyx]
  · have hopen := (P.obj b₀).val.curve.branchPoints_finite.isClosed.isOpen_compl
    have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
        (fun y => f_sm (P.realise b₀ ((P.obj b₀).val.curve.ν y))) x :=
      hSm.2.1.contMDiffAt (hopen.mem_nhds hx)
    refine hcm.congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hx] with y hy
    have hyn : y ∉ (P.obj b₀).val.curve.branchPoints := hy
    simp [g, hyn]

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
