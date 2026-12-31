import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node.Monotonicity

/-!
# Hurwitz Injectivity/Constancy Dichotomy on Punctured Disks

Given `IsothermalFibreChartsStep` and a smooth-locus limit `f_sm` along `b k → b₀`, proves that
on any small punctured holomorphic disk `D* ⊆ N₀ \ branchPoints` around a branch point
`a ∈ branchPoints`, the limit map `x ↦ f_sm (P.realise b₀ (ν₀ x))` is either constant on `D*`
or injective on `D*`.

Key ingredients:
1. Identity principle for holomorphic maps into `AN.RiemannSphere`.
2. Zero-existence under uniform convergence via the maximum modulus principle applied to `1 / f`.
3. Same-component transport along a compact path in `N₀ \ branchPoints` using a finite chain of
   isothermal fibre charts (via the Lebesgue number lemma on `[0, 1]`).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit
open ImplicitAtlas.Full.HF.TrajDMUniqueContSplit
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node

/-- A point `x : (P.obj b).val.curve.N` lies outside `branchPoints` iff its image in `P.T`
lies in `P.F.smoothLocus`. -/
lemma mem_smoothLocus_iff_not_mem_branchPoints {n : ℕ} (P : DM.CurvePatch 0 n) (b : P.B)
    (x : (P.obj b).val.curve.N) :
    (P.realise b ((P.obj b).val.curve.ν x)).val ∈
        P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) ↔
      x ∉ (P.obj b).val.curve.branchPoints := by
  constructor
  · intro hsm ⟨y, hxy, hν⟩
    have h1 : (P.geom.norm b).ν (P.norm b x) = (P.geom.norm b).ν (P.norm b y) := by
      rw [← P.descent b x, ← P.descent b y, hν]
    have hsm' : ((P.geom.norm b).ν (P.norm b x)).val ∈
        P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
      rwa [← P.descent b x]
    have heq := (P.geom.norm b).unique_lift (P.norm b x) (P.norm b y) hsm' h1
    exact hxy ((P.norm b).injective heq)
  · intro hnb
    by_contra hnsm
    obtain ⟨u, v, huv, hfib⟩ := (P.geom.norm b).two_lifts (P.realise b ((P.obj b).val.curve.ν x)) hnsm
    have hmem : P.norm b x = u ∨ P.norm b x = v := (hfib (P.norm b x)).1 (P.descent b x).symm
    rcases hmem with hu | hv
    · refine hnb ⟨(P.norm b).symm v, fun heq => huv ?_, ?_⟩
      · rw [← hu, heq, (P.norm b).apply_symm_apply]
      · apply (P.realise b).injective
        rw [P.descent b x, P.descent b ((P.norm b).symm v), (P.norm b).apply_symm_apply, hu]
        rw [(hfib u).2 (Or.inl rfl), (hfib v).2 (Or.inr rfl)]
    · refine hnb ⟨(P.norm b).symm u, fun heq => huv.symm ?_, ?_⟩
      · rw [← hv, heq, (P.norm b).apply_symm_apply]
      · apply (P.realise b).injective
        rw [P.descent b x, P.descent b ((P.norm b).symm u), (P.norm b).apply_symm_apply, hv]
        rw [(hfib v).2 (Or.inr rfl), (hfib u).2 (Or.inl rfl)]

/-- Identity principle for holomorphic maps from a connected open set `U ⊆ ℂ` into
`AN.RiemannSphere`: if `h =ᶠ[𝓝 w₀] OnePoint.some 0` at `w₀ ∈ U`, then `h ≡ OnePoint.some 0`
on all of `U`. -/
lemma identity_principle_sphere_zero {U : Set ℂ} (hU : IsOpen U) (hUc : IsConnected U)
    {h : ℂ → AN.RiemannSphere} (hh : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h U)
    {w₀ : ℂ} (hw₀ : w₀ ∈ U) (heq : h =ᶠ[𝓝 w₀] fun _ => OnePoint.some 0) :
    ∀ w ∈ U, h w = OnePoint.some 0 := by
  haveI : T2Space AN.RiemannSphere := t2Space_riemannSphere
  let S : Set ℂ := {w ∈ U | h =ᶠ[𝓝 w] fun _ => OnePoint.some 0}
  have hS_open : IsOpen S := by
    rw [isOpen_iff_eventually]
    intro w hw
    filter_upwards [hU.mem_nhds hw.1, hw.2.eventually_nhds] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hU_sub : U ⊆ S ∪ (U \ S) := fun w hw => by
    by_cases hws : w ∈ S
    · exact Or.inl hws
    · exact Or.inr ⟨hw, hws⟩
  have hUS_open : IsOpen (U \ S) := by
    rw [isOpen_iff_eventually]
    intro w ⟨hwU, hwS⟩
    by_cases hhw : h w = OnePoint.some 0
    · -- `toC ∘ h` is analytic on a small ball `B ⊆ U` around `w` where `h ≠ ∞`.
      have hcm : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω h w := hh.contMDiffAt (hU.mem_nhds hwU)
      have hne : h w ≠ OnePoint.infty := by rw [hhw]; exact OnePoint.coe_ne_infty 0
      have hcont : ContinuousAt h w := hcm.continuousAt
      have hmem : {z : ℂ | z ∈ U ∧ h z ≠ OnePoint.infty} ∈ 𝓝 w :=
        Filter.inter_mem (hU.mem_nhds hwU)
          (hcont.preimage_mem_nhds (isOpen_ne_infty.mem_nhds hne))
      obtain ⟨r, hr, hrsub⟩ := Metric.mem_nhds_iff.1 hmem
      have han : AnalyticOnNhd ℂ (AN.RiemannSphere.toC ∘ h) (Metric.ball w r) := fun z hz =>
        analyticAt_toC_of_contMDiffAt (hh.contMDiffAt (hU.mem_nhds (hrsub hz).1)) (hrsub hz).2
      -- If any `z ∈ ball w r` lies in `S`, then `toC ∘ h =ᶠ[𝓝 z] 0`, hence `toC ∘ h ≡ 0` on `ball w r`!
      have hdisj_ball : ∀ z ∈ Metric.ball w r, z ∉ S := by
        intro z hz hzS
        apply hwS
        have hzero_z : (AN.RiemannSphere.toC ∘ h) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hzS.2] with u hu
          simp [hu]
        have hall : EqOn (AN.RiemannSphere.toC ∘ h) 0 (Metric.ball w r) :=
          han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
            (convex_ball w r).isPreconnected hz hzero_z
        refine ⟨hwU, ?_⟩
        filter_upwards [Metric.ball_mem_nhds w hr] with u hu
        have hu0 : AN.RiemannSphere.toC (h u) = 0 := hall hu
        exact riemannSphere_eq_of_toC_eq (hrsub hu).2 (OnePoint.coe_ne_infty 0) hu0
      filter_upwards [Metric.ball_mem_nhds w hr] with z hz
      exact ⟨(hrsub hz).1, hdisj_ball z hz⟩
    · have hcont : ContinuousAt h w := (hh.contMDiffAt (hU.mem_nhds hwU)).continuousAt
      have hopen_ne : IsOpen {y : AN.RiemannSphere | y ≠ OnePoint.some 0} := by
        have heq : {y : AN.RiemannSphere | y ≠ OnePoint.some 0} = AN.RiemannSphere.chartInf.source := by
          ext y; exact (AN.RiemannSphere.mem_chartInf_source y).symm
        rw [heq]; exact AN.RiemannSphere.chartInf.open_source
      filter_upwards [hU.mem_nhds hwU,
        hcont.preimage_mem_nhds (hopen_ne.mem_nhds hhw)] with z hzU hzne
      exact ⟨hzU, fun hzS => hzne hzS.2.eq_of_nhds⟩
  have hdisj : Disjoint S (U \ S) := Set.disjoint_left.2 fun _ h1 h2 => h2.2 h1
  rcases hUc.isPreconnected.subset_or_subset hS_open hUS_open hdisj hU_sub with h1 | h2
  · intro w hw; exact (h1 hw).2.eq_of_nhds
  · exfalso; exact (h2 hw₀).2 ⟨hw₀, heq⟩

/-- **Zero existence via maximum modulus principle**: a holomorphic function `f` on `ball 0 ρ`
(continuous on `closedBall 0 ρ`) with `‖f 0‖ < δ / 3` and `2 * δ / 3 < ‖f w‖` on `sphere 0 ρ`
must have a zero in `ball 0 ρ`. -/
lemma maxModulus_exists_zero {f : ℂ → ℂ} {ρ δ : ℝ} (hρ : 0 < ρ) (hδ : 0 < δ)
    (hf : DiffContOnCl ℂ f (Metric.ball (0 : ℂ) ρ))
    (h0 : ‖f 0‖ < δ / 3)
    (hsph : ∀ w ∈ Metric.sphere (0 : ℂ) ρ, 2 * δ / 3 < ‖f w‖) :
    ∃ w ∈ Metric.ball (0 : ℂ) ρ, f w = 0 := by
  by_contra hno
  push_neg at hno
  have hne_cl : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, f w ≠ 0 := by
    intro w hw
    rcases lt_or_eq_of_le (Metric.mem_closedBall.1 hw) with hlt | heq
    · exact hno w (Metric.mem_ball.2 hlt)
    · have hgt := hsph w (Metric.mem_sphere.2 heq)
      intro hfw; rw [hfw, norm_zero] at hgt; linarith
  have hcl_eq : closure (Metric.ball (0 : ℂ) ρ) = Metric.closedBall (0 : ℂ) ρ :=
    closure_ball 0 hρ.ne'
  have hinv_diff : DiffContOnCl ℂ (fun w => (f w)⁻¹) (Metric.ball (0 : ℂ) ρ) := by
    refine ⟨hf.differentiableOn.inv fun w hw => hno w hw, ?_⟩
    rw [hcl_eq]
    exact (hcl_eq ▸ hf.continuousOn).inv₀ hne_cl
  have hbd : ∀ w ∈ frontier (Metric.ball (0 : ℂ) ρ), ‖(f w)⁻¹‖ ≤ (2 * δ / 3)⁻¹ := by
    intro w hw
    rw [frontier_ball (0 : ℂ) hρ.ne'] at hw
    rw [norm_inv]
    exact inv_anti₀ (by linarith) (hsph w hw).le
  have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0 : ℂ)) (r := ρ)) hinv_diff hbd
    (by rw [hcl_eq]; exact Metric.mem_closedBall_self hρ.le)
  rw [norm_inv] at hmax
  have hf0_pos : 0 < ‖f 0‖ := norm_pos_iff.2 (hne_cl 0 (Metric.mem_closedBall_self hρ.le))
  have hle : 2 * δ / 3 ≤ ‖f 0‖ := (inv_le_inv₀ hf0_pos (by linarith)).1 hmax
  linarith

/-- Two isothermal fibre charts overlapping at a smooth point `p₀` of `P.F.fibre b₀` lift to the
same connected component of `(P.obj b).val.curve.N` for all `b` near `b₀`. -/
lemma same_component_overlap {n : ℕ} {P : DM.CurvePatch 0 n} {b₀ : P.B}
    {p₁ p₂ p : P.T}
    (A : IsothermalFibreChart P b₀ p₁) (B : IsothermalFibreChart P b₀ p₂)
    (hp_proj : P.F.proj p = b₀) (hpA : p ∈ A.W) (hpB : p ∈ B.W) :
    ∀ᶠ b in 𝓝 b₀, b ∈ A.U ∧ b ∈ B.U ∧
      ∀ w₁ ∈ Metric.ball (0 : ℂ) A.r, ∀ w₂ ∈ Metric.ball (0 : ℂ) B.r,
        ConnectedComponents.mk (A.lift b w₁) = ConnectedComponents.mk (B.lift b w₂) := by
  have hAmap := A.mapsTo_W p hpA
  rw [hp_proj] at hAmap
  have hΦ_cont : ContinuousAt (fun b : P.B => A.Φ b (A.coord p)) b₀ := by
    have h1 := A.continuousOn_Φ.comp (continuous_id.prod_mk continuous_const).continuousOn
      (fun b hb => ⟨hb, hAmap.2.1⟩)
    exact h1.continuousAt (A.isOpen_U.mem_nhds A.mem_U)
  have hΦ_B : ∀ᶠ b in 𝓝 b₀, A.Φ b (A.coord p) ∈ B.W :=
    hΦ_cont.preimage_mem_nhds (B.isOpen_W.mem_nhds (by rwa [hAmap.2.2]))
  filter_upwards [A.isOpen_U.mem_nhds A.mem_U, B.isOpen_U.mem_nhds B.mem_U, hΦ_B] with
    b hbA hbB hyB
  refine ⟨hbA, hbB, fun w₁ hw₁ w₂ hw₂ => ?_⟩
  set y : P.T := A.Φ b (A.coord p)
  have hy_proj : P.F.proj y = b := A.proj_eq b hbA (A.coord p) hAmap.2.1
  have hBmap := B.mapsTo_W y hyB
  rw [hy_proj] at hBmap
  have hA_conn : IsConnected (A.lift b '' Metric.ball (0 : ℂ) A.r) :=
    ((convex_ball (0 : ℂ) A.r).isConnected ⟨0, Metric.mem_ball_self A.hr⟩).image
      (A.lift b) (A.lift_hol b hbA).continuousOn
  have hB_conn : IsConnected (B.lift b '' Metric.ball (0 : ℂ) B.r) :=
    ((convex_ball (0 : ℂ) B.r).isConnected ⟨0, Metric.mem_ball_self B.hr⟩).image
      (B.lift b) (B.lift_hol b hbB).continuousOn
  have h1 : ConnectedComponents.mk (A.lift b w₁) = ConnectedComponents.mk (A.lift b (A.coord p)) :=
    Quotient.sound (connectedComponent_eq
      (hA_conn.isPreconnected.subset_connectedComponent ⟨w₁, hw₁, rfl⟩ ⟨A.coord p, hAmap.2.1, rfl⟩))
  have h2 : ConnectedComponents.mk (B.lift b (B.coord y)) = ConnectedComponents.mk (B.lift b w₂) :=
    Quotient.sound (connectedComponent_eq
      (hB_conn.isPreconnected.subset_connectedComponent ⟨B.coord y, hBmap.2.1, rfl⟩ ⟨w₂, hw₂, rfl⟩))
  have hmid : A.lift b (A.coord p) = B.lift b (B.coord y) := by
    have hsm : y ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
      A.smooth_mem b hbA (A.coord p) hAmap.2.1
    have hν : (P.geom.norm b).ν (P.norm b (A.lift b (A.coord p))) =
        (P.geom.norm b).ν (P.norm b (B.lift b (B.coord y))) := by
      rw [← P.descent, ← P.descent]
      apply Subtype.ext
      rw [A.lift_eq b hbA (A.coord p) hAmap.2.1, B.lift_eq b hbB (B.coord y) hBmap.2.1, hBmap.2.2]
    have hsm' : ((P.geom.norm b).ν (P.norm b (A.lift b (A.coord p)))).val ∈
        P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) := by
      rw [← P.descent, A.lift_eq b hbA (A.coord p) hAmap.2.1]; exact hsm
    exact (P.norm b).injective ((P.geom.norm b).unique_lift _ _ hsm' hν)
  rw [h1, hmid, h2]

/-- Along any continuous path `γ : [0, 1] → N₀ \ branchPoints`, isothermal charts at the endpoints
lift into the same connected component of `N_{b k}` for all sufficiently large `k`. -/
lemma same_component_along_path (hIso : IsothermalFibreChartsStep) {n : ℕ} (hn : 3 ≤ n)
    (P : DM.CurvePatch 0 n) (b₀ : P.B) {b : ℕ → P.B} (hb : Tendsto b atTop (𝓝 b₀))
    {γ : ℝ → (P.obj b₀).val.curve.N} (hγ_cont : ContinuousOn γ (Set.Icc 0 1))
    (hγ_nb : ∀ s ∈ Set.Icc (0 : ℝ) 1, γ s ∉ (P.obj b₀).val.curve.branchPoints)
    {p₁ p₂ : P.T} (C₁ : IsothermalFibreChart P b₀ p₁) (C₂ : IsothermalFibreChart P b₀ p₂)
    (hp₁ : (P.realise b₀ ((P.obj b₀).val.curve.ν (γ 0))).val ∈ C₁.W)
    (hp₂ : (P.realise b₀ ((P.obj b₀).val.curve.ν (γ 1))).val ∈ C₂.W) :
    ∀ᶠ k in atTop, b k ∈ C₁.U ∧ b k ∈ C₂.U ∧
      ∀ w₁ ∈ Metric.ball (0 : ℂ) C₁.r, ∀ w₂ ∈ Metric.ball (0 : ℂ) C₂.r,
        ConnectedComponents.mk (C₁.lift (b k) w₁) = ConnectedComponents.mk (C₂.lift (b k) w₂) := by
  let q : ℝ → P.T := fun s => (P.realise b₀ ((P.obj b₀).val.curve.ν (γ s))).val
  have hq_cont : ContinuousOn q (Set.Icc 0 1) :=
    (continuous_subtype_val.comp ((P.realise b₀).continuous.comp
      (P.obj b₀).val.curve.isQuotientMap.continuous)).comp_continuousOn hγ_cont
  have hq_proj : ∀ s, P.F.proj (q s) = b₀ := fun s => (P.realise b₀ _).property
  have hq_sm : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      q s ∈ P.F.smoothLocus 𝓘(ℝ, DM.BaseModel 0 n) 𝓘(ℝ, DM.TotalModel 0 n) :=
    fun s hs => (mem_smoothLocus_iff_not_mem_branchPoints P b₀ (γ s)).2 (hγ_nb s hs)
  -- Pick an isothermal chart `Ch s` for every `s ∈ [0, 1]`.
  let Ch : ∀ s : Set.Icc (0 : ℝ) 1, IsothermalFibreChart P b₀ (q s.1) :=
    fun s => Classical.choice (hIso n hn P b₀ (q s.1) (hq_proj s.1) (hq_sm s.1 s.2))
  -- Cover `[0, 1]` by open sets `U_s` such that `q '' (U_s ∩ [0, 1]) ⊆ (Ch s).W`.
  have hcov_open : ∀ s : Set.Icc (0 : ℝ) 1, ∃ U : Set ℝ, IsOpen U ∧ s.1 ∈ U ∧
      ∀ t ∈ U ∩ Set.Icc (0 : ℝ) 1, q t ∈ (Ch s).W := by
    intro s
    have hcont_at : ContinuousWithinAt q (Set.Icc 0 1) s.1 := hq_cont s.1 s.2
    have hmem : q ⁻¹' (Ch s).W ∈ 𝓝[Set.Icc 0 1] s.1 :=
      hcont_at.preimage_mem_nhdsWithin ((Ch s).isOpen_W.mem_nhds (Ch s).mem_W)
    rw [mem_nhdsWithin] at hmem
    obtain ⟨U, hUo, hsU, hUsub⟩ := hmem
    exact ⟨U, hUo, hsU, fun t ht => hUsub ht⟩
  choose U hUo hsU hUsub using hcov_open
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUo
    (fun s hs => Set.mem_iUnion.2 ⟨⟨s, hs⟩, hsU ⟨s, hs⟩⟩)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  set N : ℕ := m + 1
  have hN_pos : (0 : ℝ) < N := by positivity
  have hstep_lt : (1 : ℝ) / N < δ := by
    rw [div_lt_iff₀ hN_pos, mul_comm]
    have h1 : 1 / δ < (N : ℝ) := lt_trans hm (by exact_mod_cast Nat.lt_succ_self m)
    exact (div_lt_iff₀ hδ_pos).1 h1
  -- For each `j : Fin N`, pick a chart `D j` covering `[j/N, (j+1)/N]`.
  have hsub_cov : ∀ j : Fin N, ∃ s : Set.Icc (0 : ℝ) 1,
      q ((j : ℝ) / N) ∈ (Ch s).W ∧ q (((j : ℕ) + 1 : ℝ) / N) ∈ (Ch s).W := by
    intro j
    have hj0 : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
    have hj1 : ((j : ℕ) + 1 : ℝ) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast j.isLt
    have hj_le : (j : ℝ) / N ≤ 1 :=
      le_trans (div_le_div_of_nonneg_right (by linarith) hN_pos.le) hj1
    have hj_mem : (j : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := ⟨hj0, hj_le⟩
    have hj1_mem : ((j : ℕ) + 1 : ℝ) / N ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hj1⟩
    obtain ⟨s, hs⟩ := hleb ((j : ℝ) / N) hj_mem
    refine ⟨s, hUsub s _ ⟨hs (Metric.mem_ball_self hδ_pos), hj_mem⟩,
      hUsub s _ ⟨hs ?_, hj1_mem⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    have hdiff : ((j : ℕ) + 1 : ℝ) / N - (j : ℝ) / N = 1 / N := by ring
    rw [hdiff, abs_of_pos (by positivity)]
    exact hstep_lt
  choose idx hidxL hidxR using hsub_cov
  -- Overlap at `0`, at every interior knot `(j+1)/N`, and at `1`!
  have hov_start := same_component_overlap C₁ (Ch (idx ⟨0, Nat.succ_pos m⟩)) (hq_proj 0)
    hp₁ (by simpa using hidxL ⟨0, Nat.succ_pos m⟩)
  have hov_end := same_component_overlap (Ch (idx ⟨m, Nat.lt_succ_self m⟩)) C₂ (hq_proj 1)
    (by
      have h1 : (((m : ℕ) + 1 : ℝ) / N) = 1 := by
        simp only [N, Nat.cast_add, Nat.cast_one]
        exact div_self (by positivity)
      simpa [h1] using hidxR ⟨m, Nat.lt_succ_self m⟩) hp₂
  have hov_mid : ∀ j : Fin m, ∀ᶠ b' in 𝓝 b₀,
      b' ∈ (Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).U ∧
      b' ∈ (Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).U ∧
      ∀ w₁ ∈ Metric.ball (0 : ℂ) (Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).r,
      ∀ w₂ ∈ Metric.ball (0 : ℂ) (Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).r,
        ConnectedComponents.mk ((Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).lift b' w₁) =
        ConnectedComponents.mk ((Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).lift b' w₂) :=
    fun j => same_component_overlap (Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
      (Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)) (hq_proj (((j.1 : ℕ) + 1 : ℝ) / N))
      (hidxR ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (by simpa using hidxL ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
  have hall_mid : ∀ᶠ b' in 𝓝 b₀, ∀ j : Fin m,
      ∀ w₁ ∈ Metric.ball (0 : ℂ) (Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).r,
      ∀ w₂ ∈ Metric.ball (0 : ℂ) (Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).r,
        ConnectedComponents.mk ((Ch (idx ⟨j.1, Nat.lt_succ_of_lt j.2⟩)).lift b' w₁) =
        ConnectedComponents.mk ((Ch (idx ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)).lift b' w₂) := by
    rw [Filter.eventually_all]
    intro j
    filter_upwards [hov_mid j] with b' hb'
    exact hb'.2.2
  have hnb : ∀ᶠ b' in 𝓝 b₀, b' ∈ C₁.U ∧ b' ∈ C₂.U ∧
      ∀ w₁ ∈ Metric.ball (0 : ℂ) C₁.r, ∀ w₂ ∈ Metric.ball (0 : ℂ) C₂.r,
        ConnectedComponents.mk (C₁.lift b' w₁) = ConnectedComponents.mk (C₂.lift b' w₂) := by
    filter_upwards [hov_start, hov_end, hall_mid] with b' hst hend hmid
    refine ⟨hst.1, hend.2.1, fun w₁ hw₁ w₂ hw₂ => ?_⟩
    have hchain : ∀ (j : ℕ) (hj : j ≤ m),
        ConnectedComponents.mk ((Ch (idx ⟨0, Nat.succ_pos m⟩)).lift b' 0) =
        ConnectedComponents.mk ((Ch (idx ⟨j, Nat.lt_succ_of_le hj⟩)).lift b' 0) := by
      intro j
      induction j with
      | zero => intro _; rfl
      | succ j ih =>
        intro hj
        have hlt : j < m := Nat.lt_of_succ_le hj
        rw [ih hlt.le]
        exact hmid ⟨j, hlt⟩ 0 (Metric.mem_ball_self (Ch _).hr) 0 (Metric.mem_ball_self (Ch _).hr)
    calc ConnectedComponents.mk (C₁.lift b' w₁)
        = ConnectedComponents.mk ((Ch (idx ⟨0, Nat.succ_pos m⟩)).lift b' 0) :=
          hst.2.2 w₁ hw₁ 0 (Metric.mem_ball_self (Ch _).hr)
      _ = ConnectedComponents.mk ((Ch (idx ⟨m, Nat.lt_succ_self m⟩)).lift b' 0) :=
          hchain m le_rfl
      _ = ConnectedComponents.mk (C₂.lift b' w₂) :=
          hend.2.2 0 (Metric.mem_ball_self (Ch _).hr) w₂ hw₂
  exact hb.eventually hnb

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Cont.Node
