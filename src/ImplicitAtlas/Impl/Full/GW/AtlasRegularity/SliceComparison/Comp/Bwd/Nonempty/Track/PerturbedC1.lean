import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.RhsCloseness

/-!
# Perturbed `C¹`-Closeness at Any Representative

Proves `perturbed_c1_close_at_rep`: for any representative `r₀` with `r₀.classOf ∈ V_patch pd`
and fixed local fibre trivializations `trivs` around `a`, every `r₁` in an open neighborhood
`V_c1 ∋ r₀.classOf` in `thickenedTopology gm` has chart pullback `v₁` `C¹`-close to `v₀` on
`ball 0 R₂`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.CauchyBounds
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PertTermSmooth
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.ThickenedChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.RhsCloseness

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PerturbedC1

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

private lemma isOpen_param_preimage (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    (i : ι) (W : Set (α i).E) (hW : @IsOpen _ (moduleTopology ℝ (α i).E) W) :
    @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm)
      {y : ThickenedMapSpace J β α | sParam i y ∈ W} := by
  have hpi : @IsOpen _ (paramTopology α) {e : ∀ j : ι, (α j).E | e i ∈ W} :=
    @IsOpen.preimage _ _ (paramTopology α) (moduleTopology ℝ (α i).E) (fun e => e i)
      (@continuous_apply ι (fun j => (α j).E) (fun j => moduleTopology ℝ (α j).E) i) W hW
  have hind : @IsOpen (ThickenedMapSpace J β α)
      (TopologicalSpace.induced (sAll (J := J) (β := β) (α := α)) (paramTopology α))
      (sAll (J := J) (β := β) (α := α) ⁻¹' {e : ∀ j : ι, (α j).E | e i ∈ W}) := ⟨_, hpi, rfl⟩
  have heq : (sAll (J := J) (β := β) (α := α) ⁻¹' {e : ∀ j : ι, (α j).E | e i ∈ W}) =
      {y : ThickenedMapSpace J β α | sParam i y ∈ W} := by
    ext y
    induction y using Quotient.inductionOn with
    | _ r => rfl
  rw [← heq]
  exact (inf_le_right : thickenedTopology (J := J) (β := β) (α := α) gm ≤ _) _ hind

private lemma isCompact_cthickening_of_isCompact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {K : Set F} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ) :
    IsCompact (Metric.cthickening ρ K) := by
  refine Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening ?_
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn continuousOn_id
  refine isBounded_iff_forall_norm_le.mpr ⟨C + ρ + 1, fun x hx => ?_⟩
  have hlt : Metric.infDist x K < ρ + 1 := by
    have hle : Metric.infDist x K ≤ ρ := by
      rw [Metric.infDist]
      exact ENNReal.toReal_le_of_le_ofReal hρ.le (Metric.mem_cthickening_iff.mp hx)
    linarith
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · simp [Metric.cthickening_empty] at hx
  · obtain ⟨y, hyK, hxy⟩ := (Metric.infDist_lt_iff hKne).mp hlt
    rw [dist_eq_norm] at hxy
    calc ‖x‖ = ‖(x - y) + y‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ (ρ + 1) + C := add_le_add (le_of_lt hxy) (hC y hyK)
      _ = C + ρ + 1 := by ring

set_option maxHeartbeats 1200000 in
/-- At any representative `r₀` in `V_patch pd`, using fixed local fibre trivializations `trivs`
around `a`, every `r₁` in an open neighborhood `V_c1 ∋ r₀.classOf` has chart pullback `v₁`
`C¹`-close to `v₀` on `ball 0 R₂`. -/
theorem perturbed_c1_close_at_rep
    (hC1 : PerturbedC1Close)
    (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    {p_i : ∀ i : ι, (pd i).Q.T} (trivs : ∀ i : ι, LocalFibreTriv (pd i).Q (pd i).b₀ (p_i i))
    (c : PartialHomeomorph X E)
    (hc : letI := J.ac.manifold; c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X)
    (r₀ : StableThickened J β α) (hr₀_V : r₀.classOf ∈ V_patch pd)
    (hb₀_U : ∀ i : ι, baseMap pd i r₀.classOf ∈ (trivs i).U_B)
    (hb₀_tgt : ∀ i : ι, baseMap pd i r₀.classOf ∈ (pd i).f.target)
    (hb₀_cb : ∀ i : ι, baseMap pd i r₀.classOf ∈ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source)
    (κ₀_i : ∀ i : ι, MarkedCurve.Iso r₀.val.domain
      (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (baseMap pd i r₀.classOf)).val))
    (hκ₀_i : ∀ i x, (pd i).u (r₀.val.φ i x) =
      ((pd i).Q.realise (baseMap pd i r₀.classOf) ((κ₀_i i).hom x)).val)
    {R_eval R₁ R₂ : ℝ} (hR₂_pos : 0 < R₂) (hR₂_lt : R₂ < R₁)
    (hR₁_lt : R₁ < R_eval) (hReval_lt : R_eval < (trivs i₀).R)
    (hmaps₀_c : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      r₀.val.u (domPt pd i₀ (trivs i₀) r₀ (baseMap pd i₀ r₀.classOf) (hb₀_U i₀) (κ₀_i i₀) z
        (closedBall_subset_ball hReval_lt hz)) ∈ c.source)
    (hmaps₀_i : ∀ (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      (pd i).u (r₀.val.φ i (domPt pd i₀ (trivs i₀) r₀ (baseMap pd i₀ r₀.classOf) (hb₀_U i₀) (κ₀_i i₀) z
        (closedBall_subset_ball hReval_lt hz))) ∈ (trivs i).W_T)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V_c1 : Set (ThickenedMapSpace J β α),
      @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V_c1 ∧
      r₀.classOf ∈ V_c1 ∧ V_c1 ⊆ V_patch pd ∧
      (∀ y ∈ V_c1, ∀ i : ι,
        baseMap pd i y ∈ (trivs i).U_B ∧
        baseMap pd i y ∈ (pd i).f.target ∧
        baseMap pd i y ∈ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source) ∧
      ∀ (r₁ : StableThickened J β α) (_hr₁ : r₁.classOf ∈ V_c1)
        (hb₁_U : baseMap pd i₀ r₁.classOf ∈ (trivs i₀).U_B)
        (κ₁ : MarkedCurve.Iso r₁.val.domain
          (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r₁.classOf)).val)),
        (∀ x, (pd i₀).u (r₁.val.φ i₀ x) =
          ((pd i₀).Q.realise (baseMap pd i₀ r₁.classOf) (κ₁.hom x)).val) →
        let v₀ : ℂ → E := fun z =>
          if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
            c (r₀.val.u (domPt pd i₀ (trivs i₀) r₀ (baseMap pd i₀ r₀.classOf) (hb₀_U i₀) (κ₀_i i₀) z hz))
          else 0
        let v₁ : ℂ → E := fun z =>
          if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
            c (r₁.val.u (domPt pd i₀ (trivs i₀) r₁ (baseMap pd i₀ r₁.classOf) hb₁_U κ₁ z hz))
          else 0
        (∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
          r₁.val.u (domPt pd i₀ (trivs i₀) r₁ (baseMap pd i₀ r₁.classOf) hb₁_U κ₁ z
            (closedBall_subset_ball hReval_lt hz)) ∈ c.source) ∧
        (∀ (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
          (pd i).u (r₁.val.φ i (domPt pd i₀ (trivs i₀) r₁ (baseMap pd i₀ r₁.classOf) hb₁_U κ₁ z
            (closedBall_subset_ball hReval_lt hz))) ∈ (trivs i).W_T) ∧
        ContDiffOn ℝ ∞ v₁ (ball 0 R₁) ∧
        (∀ z ∈ ball (0 : ℂ) R₂, ‖v₁ z - v₀ z‖ < ε ∧ ‖fderiv ℝ v₁ z - fderiv ℝ v₀ z‖ < ε) := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  have hR₁_pos : 0 < R₁ := lt_trans hR₂_pos hR₂_lt
  have hReval_pos : 0 < R_eval := lt_trans hR₁_pos hR₁_lt
  have hR₁_le : R₁ ≤ (trivs i₀).R := (lt_trans hR₁_lt hReval_lt).le
  let b₀ : ∀ i : ι, (pd i).Q.B := fun i => baseMap pd i r₀.classOf
  let v₀ : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      c (r₀.val.u (domPt pd i₀ (trivs i₀) r₀ (b₀ i₀) (hb₀_U i₀) (κ₀_i i₀) z hz))
    else 0
  let g₀ : ∀ i : ι, ℂ → ℂ := fun i z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      (trivs i).coord ((pd i).u (r₀.val.φ i
        (domPt pd i₀ (trivs i₀) r₀ (b₀ i₀) (hb₀_U i₀) (κ₀_i i₀) z hz)))
    else 0
  let F₀ : ℂ × E → E := rhsChart pd trivs c b₀ g₀ r₀.val.param
  -- PDE and smoothness for r₀ on ball 0 R_eval
  have hr₀_φ_src : ∀ i x, r₀.val.φ i x ∈ (pd i).u.source := fun i x =>
    hr₀_V ((fun j => r₀.val.φ j x), r₀.val.u x) ⟨x, rfl⟩ i
  have hpde₀_eval := thickened_chart_pde pd i₀ trivs c hc r₀ b₀ hb₀_U hb₀_tgt hb₀_cb κ₀_i hκ₀_i
    hr₀_φ_src hReval_lt.le
    (fun z hz => hmaps₀_c z (ball_subset_closedBall hz))
    (fun i z hz => hmaps₀_i i z (ball_subset_closedBall hz))
  have hv₀_sm_eval : ContDiffOn ℝ ∞ v₀ (ball 0 R_eval) := hpde₀_eval.1
  have hv₀_sm : ContDiffOn ℝ ∞ v₀ (ball 0 R₁) := hv₀_sm_eval.mono (Metric.ball_subset_ball hR₁_lt.le)
  have hF₀_sm : ContDiffOn ℝ ∞ F₀ (ball 0 R₁ ×ˢ c.target) :=
    hpde₀_eval.2.1.mono (Set.prod_mono (Metric.ball_subset_ball hR₁_lt.le) Subset.rfl)
  have hv₀_pde : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v₀ z Complex.I - chartJ J c (v₀ z) (fderiv ℝ v₀ z 1) = F₀ (z, v₀ z) :=
    fun z hz => hpde₀_eval.2.2.1 z (Metric.ball_subset_ball hR₁_lt.le hz)
  have hg₀_diff : ∀ i : ι, DifferentiableOn ℂ (g₀ i) (ball 0 R_eval) := fun i =>
    (transition_holomorphic pd i₀ i (trivs i₀) (trivs i) r₀ (hb₀_U i₀) (hb₀_U i) (κ₀_i i₀) (κ₀_i i)
      (hκ₀_i i) hReval_lt.le (fun z hz => hmaps₀_i i z (ball_subset_closedBall hz))).1
  -- Compact thickening K_y and open neighborhood U_y around v₀ '' closedBall 0 R₁ in c.target
  let K_y0 : Set E := v₀ '' closedBall (0 : ℂ) R₁
  have hKy0_comp : IsCompact K_y0 :=
    (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
      (hv₀_sm_eval.continuousOn.mono (closedBall_subset_ball hR₁_lt))
  have hKy0_sub : K_y0 ⊆ c.target := by
    rintro _ ⟨z, hz, rfl⟩
    have hz_ev : z ∈ closedBall (0 : ℂ) R_eval := Metric.closedBall_subset_closedBall hR₁_lt.le hz
    dsimp only [v₀]
    rw [dif_pos (closedBall_subset_ball hReval_lt hz_ev)]
    exact c.map_source (hmaps₀_c z hz_ev)
  obtain ⟨ρ_y, hρy_pos, hρy_sub⟩ := hKy0_comp.exists_thickening_subset_open c.open_target hKy0_sub
  let U_y : Set E := Metric.thickening (ρ_y / 2) K_y0
  let K_y : Set E := Metric.cthickening (ρ_y / 2) K_y0
  have hUy_open : IsOpen U_y := Metric.isOpen_thickening
  have hUy_sub_Ky : U_y ⊆ K_y := Metric.thickening_subset_cthickening (ρ_y / 2) K_y0
  have hKy_sub_tgt : K_y ⊆ c.target := fun x hx => hρy_sub <| by
    rw [Metric.mem_thickening_iff_infEdist_lt]
    exact lt_of_le_of_lt (Metric.mem_cthickening_iff.mp hx)
      ((ENNReal.ofReal_lt_ofReal_iff hρy_pos).mpr (half_lt_self hρy_pos))
  have hUy_sub_tgt : U_y ⊆ c.target := hUy_sub_Ky.trans hKy_sub_tgt
  have hKy_comp : IsCompact K_y := isCompact_cthickening_of_isCompact hKy0_comp (half_pos hρy_pos)
  have hv₀_maps_Uy : Set.MapsTo v₀ (ball 0 R₁) U_y := fun z hz =>
    Metric.self_subset_thickening (half_pos hρy_pos) K_y0 ⟨z, ball_subset_closedBall hz, rfl⟩
  -- Apply rescaled_perturbed_c1_close
  obtain ⟨δ_pde, hδpde_pos, hδpde⟩ := rescaled_perturbed_c1_close hC1 (chartJ J c) U_y hUy_open
    ((chartJ_contDiffOn J c hc).mono hUy_sub_tgt)
    (fun y hy w => chartJ_sq J c hc (hUy_sub_tgt hy) w)
    v₀ F₀ hR₁_pos hR₂_pos hR₂_lt hv₀_maps_Uy hv₀_sm
    (hF₀_sm.mono (Set.prod_mono Subset.rfl hUy_sub_tgt)) hv₀_pde hε
  -- Per-index compact sets K_β, K_w, K_dw and pertTerm_c1_close_single
  let N_ι : ℝ := (Fintype.card ι : ℝ) + 1
  have hNι_pos : 0 < N_ι := by positivity
  let ε_i : ℝ := δ_pde / N_ι
  have hεi_pos : 0 < ε_i := div_pos hδpde_pos hNι_pos
  have hper_i : ∀ i : ι,
      ∃ (ρ_β ρ_w δ_q : ℝ) (W_e : Set (α i).E),
        0 < ρ_β ∧ 0 < ρ_w ∧ 0 < δ_q ∧
        @IsOpen _ (moduleTopology ℝ (α i).E) W_e ∧ r₀.val.param i ∈ W_e ∧
        closedBall ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₀ i)) ρ_β ⊆
          (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).target ∩
            (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).symm ⁻¹' ((trivs i).U_B ∩ (pd i).f.target) ∧
        (∀ (e : (α i).E), e ∈ W_e →
          ∀ (β_b : BaseModel g (n + (α i).r)),
            ‖β_b - (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₀ i)‖ < min ρ_β δ_q →
          ∀ (g_f : ℂ → ℂ), DifferentiableOn ℂ g_f (ball 0 R₁) →
          ∀ z ∈ ball (0 : ℂ) R₁,
            ‖g_f z - g₀ i z‖ < min ρ_w δ_q →
            ‖deriv g_f z - deriv (g₀ i) z‖ < min 1 δ_q →
            ‖deriv (deriv g_f) z - deriv (deriv (g₀ i)) z‖ < δ_q →
          ∀ y ∈ K_y,
            let F_i : ℂ × E → E := fun p =>
              pertTerm pd i (trivs i) c e (β_b, g_f p.1, deriv g_f p.1, p.2)
            let F₀_i : ℂ × E → E := fun p =>
              pertTerm pd i (trivs i) c (r₀.val.param i)
                ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₀ i), g₀ i p.1, deriv (g₀ i) p.1, p.2)
            ‖F_i (z, y) - F₀_i (z, y)‖ < ε_i ∧
            ‖fderiv ℝ F_i (z, y) - fderiv ℝ F₀_i (z, y)‖ < ε_i) := by
    intro i
    let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
    let U_β : Set (BaseModel g (n + (α i).r)) :=
      cb.target ∩ cb.symm ⁻¹' ((trivs i).U_B ∩ (pd i).f.target)
    have hUβ_open : IsOpen U_β :=
      cb.continuousOn_symm.isOpen_inter_preimage cb.open_target
        ((trivs i).U_B_open.inter (pd i).f.open_target)
    have hβ₀_mem : cb (b₀ i) ∈ U_β :=
      ⟨cb.map_source (hb₀_cb i), by
        show cb.symm (cb (b₀ i)) ∈ (trivs i).U_B ∩ (pd i).f.target
        rw [cb.left_inv (hb₀_cb i)]
        exact ⟨hb₀_U i, hb₀_tgt i⟩⟩
    obtain ⟨ρ_β', hρβ'_pos, hρβ'_sub⟩ := Metric.isOpen_iff.mp hUβ_open (cb (b₀ i)) hβ₀_mem
    let ρ_β : ℝ := ρ_β' / 2
    have hρβ_pos : 0 < ρ_β := half_pos hρβ'_pos
    have hKβ_sub : closedBall (cb (b₀ i)) ρ_β ⊆ U_β :=
      (closedBall_subset_ball (half_lt_self hρβ'_pos)).trans hρβ'_sub
    -- K_w around g₀ i '' closedBall 0 R₁
    let K_w0 : Set ℂ := (g₀ i) '' closedBall (0 : ℂ) R₁
    have hKw0_comp : IsCompact K_w0 :=
      (isCompact_closedBall (0 : ℂ) R₁).image_of_continuousOn
        ((hg₀_diff i).continuousOn.mono (closedBall_subset_ball hR₁_lt))
    have hKw0_sub : K_w0 ⊆ ball (0 : ℂ) (trivs i).R := by
      rintro _ ⟨z, hz, rfl⟩
      have hz_ev : z ∈ closedBall (0 : ℂ) R_eval := Metric.closedBall_subset_closedBall hR₁_lt.le hz
      dsimp only [g₀]
      rw [dif_pos (closedBall_subset_ball hReval_lt hz_ev)]
      exact (trivs i).W_T_coord _ (hmaps₀_i i z hz_ev)
    obtain ⟨ρ_w', hρw'_pos, hρw'_sub⟩ :=
      hKw0_comp.exists_thickening_subset_open isOpen_ball hKw0_sub
    let ρ_w : ℝ := ρ_w' / 2
    have hρw_pos : 0 < ρ_w := half_pos hρw'_pos
    let K_w : Set ℂ := Metric.cthickening ρ_w K_w0
    have hKw_comp : IsCompact K_w := isCompact_cthickening_of_isCompact hKw0_comp hρw_pos
    have hKw_sub : K_w ⊆ ball (0 : ℂ) (trivs i).R := fun x hx => hρw'_sub <| by
      rw [Metric.mem_thickening_iff_infEdist_lt]
      exact lt_of_le_of_lt (Metric.mem_cthickening_iff.mp hx)
        ((ENNReal.ofReal_lt_ofReal_iff hρw'_pos).mpr (half_lt_self hρw'_pos))
    -- Derivative bounds M_dw, M_ddw for g₀ i on closedBall 0 R₁
    have hdg₀_an := ((hg₀_diff i).analyticOnNhd isOpen_ball).deriv
    have hddg₀_an := hdg₀_an.deriv
    obtain ⟨C1, hC1_b⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      (hdg₀_an.continuousOn.mono (closedBall_subset_ball hR₁_lt))
    obtain ⟨C2, hC2_b⟩ := (isCompact_closedBall (0 : ℂ) R₁).exists_bound_of_continuousOn
      (hddg₀_an.continuousOn.mono (closedBall_subset_ball hR₁_lt))
    let M_dw : ℝ := max C1 0
    let M_ddw : ℝ := max C2 0
    let K_dw : Set ℂ := closedBall (0 : ℂ) (M_dw + 1)
    obtain ⟨δ_q, W_e, hδq_pos, hWe_open, he₀_We, hsingle⟩ :=
      pertTerm_c1_close_single pd i (trivs i) c hc
        (closedBall (cb (b₀ i)) ρ_β) (isCompact_closedBall _ _) hKβ_sub
        K_w K_dw hKw_comp hKw_sub (isCompact_closedBall _ _)
        K_y hKy_comp hKy_sub_tgt M_dw M_ddw (le_max_right _ _) (le_max_right _ _)
        (r₀.val.param i) hεi_pos
    refine ⟨ρ_β, ρ_w, δ_q, W_e, hρβ_pos, hρw_pos, hδq_pos, hWe_open, he₀_We, hKβ_sub, ?_⟩
    intro e he β_b hβ g_f hg_f z hz hgz hdgz hddgz y hy
    have hz_cl : z ∈ closedBall (0 : ℂ) R₁ := ball_subset_closedBall hz
    have hβ_K : β_b ∈ closedBall (cb (b₀ i)) ρ_β := by
      rw [mem_closedBall, dist_eq_norm]
      exact le_of_lt (lt_of_lt_of_le hβ (min_le_left _ _))
    have hβ₀_K : cb (b₀ i) ∈ closedBall (cb (b₀ i)) ρ_β := mem_closedBall_self (le_of_lt hρβ_pos)
    have hβ_d : ‖β_b - cb (b₀ i)‖ < δ_q := lt_of_lt_of_le hβ (min_le_right _ _)
    have hg₀_Kw : g₀ i z ∈ K_w :=
      Metric.thickening_subset_cthickening ρ_w K_w0
        (Metric.self_subset_thickening hρw_pos K_w0 ⟨z, hz_cl, rfl⟩)
    have hgf_Kw : g_f z ∈ K_w := by
      apply Metric.thickening_subset_cthickening ρ_w K_w0
      rw [Metric.mem_thickening_iff]
      exact ⟨g₀ i z, ⟨z, hz_cl, rfl⟩, by
        rw [dist_eq_norm]; exact lt_of_lt_of_le hgz (min_le_left _ _)⟩
    have hdg₀_le : ‖deriv (g₀ i) z‖ ≤ M_dw := le_trans (hC1_b z hz_cl) (le_max_left _ _)
    have hddg₀_le : ‖deriv (deriv (g₀ i)) z‖ ≤ M_ddw := le_trans (hC2_b z hz_cl) (le_max_left _ _)
    have hdg₀_Kdw : deriv (g₀ i) z ∈ K_dw := by
      rw [mem_closedBall_zero_iff]; linarith
    have hdgf_Kdw : deriv g_f z ∈ K_dw := by
      rw [mem_closedBall_zero_iff]
      calc ‖deriv g_f z‖ = ‖(deriv g_f z - deriv (g₀ i) z) + deriv (g₀ i) z‖ := by ring_nf
        _ ≤ ‖deriv g_f z - deriv (g₀ i) z‖ + ‖deriv (g₀ i) z‖ := norm_add_le _ _
        _ ≤ 1 + M_dw := add_le_add (le_of_lt (lt_of_lt_of_le hdgz (min_le_left _ _))) hdg₀_le
        _ = M_dw + 1 := by ring
    exact hsingle e he β_b (cb (b₀ i)) hβ_K hβ₀_K hβ_d g_f (g₀ i)
      hg_f ((hg₀_diff i).mono (Metric.ball_subset_ball hR₁_lt.le)) z hz
      hgf_Kw hg₀_Kw hdgf_Kdw hdg₀_Kdw hdg₀_le hddg₀_le
      (lt_of_lt_of_le hgz (min_le_right _ _)) (lt_of_lt_of_le hdgz (min_le_right _ _)) hddgz y hy
  choose ρ_β ρ_w δ_q W_e hρβ_pos hρw_pos hδq_pos hWe_open he₀_We hKβ_sub hsingle_i using hper_i
  -- Choose uniform C⁰ tolerance δ_c0 across all i : ι
  have hgap : 0 < R_eval - R₁ := sub_pos.mpr hR₁_lt
  let c0_req : ι → ℝ := fun i =>
    min (min (ρ_w i) (δ_q i))
      (min ((min 1 (δ_q i)) * (R_eval - R₁) / 3) ((δ_q i) * (R_eval - R₁) ^ 2 / 17))
  have hc0_req_pos : ∀ i : ι, 0 < c0_req i := fun i => by
    dsimp only [c0_req]
    refine lt_min (lt_min (hρw_pos i) (hδq_pos i)) (lt_min ?_ ?_)
    · have : 0 < min 1 (δ_q i) := lt_min one_pos (hδq_pos i)
      positivity
    · have := hδq_pos i; positivity
  let δ_c0 : ℝ := min (min ε (min δ_pde (ρ_y / 2)))
    (Finset.univ.inf' ⟨i₀, Finset.mem_univ i₀⟩ c0_req)
  have hδc0_pos : 0 < δ_c0 :=
    lt_min (lt_min hε (lt_min hδpde_pos (half_pos hρy_pos)))
      ((Finset.lt_inf'_iff _).mpr fun i _ => hc0_req_pos i)
  -- Apply hausdorff_implies_c0_eval to combined (coord_i, c) evaluation
  let O_F : Set ((∀ i : ι, (α i).C) × X) :=
    {p | (∀ i : ι, p.1 i ∈ (pd i).u.source ∧ (pd i).u (p.1 i) ∈ (trivs i).W_T) ∧ p.2 ∈ c.source}
  let F_eval : ((∀ i : ι, (α i).C) × X) → (ι → ℂ) × E :=
    fun p => ((fun i => (trivs i).coord ((pd i).u (p.1 i))), c p.2)
  have hOF_open : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _) O_F := by
    have h1 : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _)
        {p | ∀ i : ι, p.1 i ∈ (pd i).u.source ∧ (pd i).u (p.1 i) ∈ (trivs i).W_T} := by
      have heq : {p : (∀ i : ι, (α i).C) × X |
          ∀ i : ι, p.1 i ∈ (pd i).u.source ∧ (pd i).u (p.1 i) ∈ (trivs i).W_T} =
          ⋂ i : ι, {p : (∀ i : ι, (α i).C) × X |
            p.1 i ∈ (pd i).u.source ∧ (pd i).u (p.1 i) ∈ (trivs i).W_T} := by ext p; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun i => ?_
      have hu_i : @IsOpen ((∀ j : ι, (α j).C) × X) (@instTopologicalSpaceProd _ _ _ _)
          {p | p.1 i ∈ (pd i).u.source} :=
        (pd i).u.open_source.preimage ((continuous_apply i).comp continuous_fst)
      have hcomp : @ContinuousOn ((∀ j : ι, (α j).C) × X) (pd i).Q.T
          (@instTopologicalSpaceProd _ _ _ _) _ (fun p => (pd i).u (p.1 i))
          {p | p.1 i ∈ (pd i).u.source} :=
        (pd i).u.continuousOn.comp ((continuous_apply i).comp continuous_fst).continuousOn
          (fun _ hp => hp)
      exact hcomp.isOpen_inter_preimage hu_i (trivs i).W_T_open
    exact h1.inter (c.open_source.preimage continuous_snd)
  have hF_cont : @ContinuousOn _ _ (@instTopologicalSpaceProd _ _ _ _) _ F_eval O_F := by
    refine ContinuousOn.prod ?_ (c.continuousOn.comp continuousOn_snd fun p hp => hp.2)
    rw [continuousOn_pi]
    intro i
    exact (trivs i).coord_cont.comp
      ((pd i).u.continuousOn.comp ((continuous_apply i).comp continuous_fst).continuousOn
        (fun p hp => (hp.1 i).1))
      (fun p hp => (hp.1 i).2)
  have hmaps₀_OF : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      let w := domPt pd i₀ (trivs i₀) r₀ (b₀ i₀) (hb₀_U i₀) (κ₀_i i₀) z (closedBall_subset_ball hReval_lt hz)
      ((fun i => r₀.val.φ i w), r₀.val.u w) ∈ O_F := fun z hz =>
    ⟨fun i => ⟨hr₀_φ_src i _, hmaps₀_i i z hz⟩, hmaps₀_c z hz⟩
  obtain ⟨V_eval, hVeval_open, hr₀_Veval, hVeval_sub, _, hVeval_close⟩ :=
    hausdorff_implies_c0_eval gm pd i₀ (trivs i₀) r₀ hr₀_V (hb₀_U i₀) (κ₀_i i₀) (hκ₀_i i₀)
      hReval_pos hReval_lt O_F hOF_open F_eval hF_cont hmaps₀_OF hδc0_pos
  -- Intersect with base-chart neighborhoods and parameter neighborhoods
  let U_Bi : ∀ i : ι, Set (pd i).Q.B := fun i =>
    let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
    ((trivs i).U_B ∩ (pd i).f.target ∩ cb.source) ∩
      cb ⁻¹' ball (cb (b₀ i)) (min (ρ_β i) (δ_q i))
  have hUBi_open : ∀ i : ι, IsOpen (U_Bi i) := fun i => by
    let cb := chartAt (BaseModel g (n + (α i).r)) (pd i).b₀
    have h1 : IsOpen ((trivs i).U_B ∩ (pd i).f.target ∩ cb.source) :=
      ((trivs i).U_B_open.inter (pd i).f.open_target).inter cb.open_source
    have h2 : ContinuousOn cb ((trivs i).U_B ∩ (pd i).f.target ∩ cb.source) :=
      cb.continuousOn.mono (fun _ h => h.2)
    exact h2.isOpen_inter_preimage h1 isOpen_ball
  have hb₀_UBi : ∀ i : ι, b₀ i ∈ U_Bi i := fun i =>
    ⟨⟨⟨hb₀_U i, hb₀_tgt i⟩, hb₀_cb i⟩,
      mem_ball_self (lt_min (hρβ_pos i) (hδq_pos i))⟩
  let V_c1 : Set (ThickenedMapSpace J β α) :=
    V_eval ∩
    (⋂ i : ι, V_patch pd ∩ baseMap pd i ⁻¹' U_Bi i) ∩
    (⋂ i : ι, {y : ThickenedMapSpace J β α | sParam i y ∈ W_e i})
  have hVc1_open : IsOpen V_c1 :=
    (hVeval_open.inter (isOpen_iInter_of_finite fun i =>
      (continuousOn_baseMap gm pd i).isOpen_inter_preimage (isOpen_V_patch gm pd) (hUBi_open i))).inter
      (isOpen_iInter_of_finite fun i => isOpen_param_preimage gm i (W_e i) (hWe_open i))
  have hr₀_Vc1 : r₀.classOf ∈ V_c1 :=
    ⟨⟨hr₀_Veval, Set.mem_iInter.mpr fun i => ⟨hr₀_V, hb₀_UBi i⟩⟩,
      Set.mem_iInter.mpr fun i => he₀_We i⟩
  refine ⟨V_c1, hVc1_open, hr₀_Vc1, fun y hy => hVeval_sub hy.1.1,
    fun y hy i => by
      have hi := (Set.mem_iInter.mp hy.1.2 i).2
      exact ⟨hi.1.1.1, hi.1.1.2, hi.1.2⟩, ?_⟩
  intro r₁ hr₁ hb₁_U κ₁ hκ₁
  have hr₁_V : r₁.classOf ∈ V_patch pd := hVeval_sub hr₁.1.1
  have hr₁_φ_src : ∀ i x, r₁.val.φ i x ∈ (pd i).u.source := fun i x =>
    hr₁_V ((fun j => r₁.val.φ j x), r₁.val.u x) ⟨x, rfl⟩ i
  let b₁ : ∀ i : ι, (pd i).Q.B := fun i => baseMap pd i r₁.classOf
  have hb₁_all : ∀ i : ι, b₁ i ∈ U_Bi i := fun i => (Set.mem_iInter.mp hr₁.1.2 i).2
  have hb₁_Ui : ∀ i : ι, b₁ i ∈ (trivs i).U_B := fun i => (hb₁_all i).1.1.1
  have hb₁_tgti : ∀ i : ι, b₁ i ∈ (pd i).f.target := fun i => (hb₁_all i).1.1.2
  have hb₁_cbi : ∀ i : ι, b₁ i ∈ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source :=
    fun i => (hb₁_all i).1.2
  -- Choose κ₁_i matching κ₁ at i₀
  have hex_κ : ∀ i : ι, ∃ κ : MarkedCurve.Iso r₁.val.domain
      (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (b₁ i)).val),
      ∀ x, (pd i).u (r₁.val.φ i x) = ((pd i).Q.realise (b₁ i) (κ.hom x)).val :=
    fun i => exists_fibre_iso pd i hr₁_V r₁ rfl
  let κ₁_i : ∀ i : ι, MarkedCurve.Iso r₁.val.domain
      (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (b₁ i)).val) :=
    fun i => if h : i = i₀ then h ▸ κ₁ else (hex_κ i).choose
  have hκ₁_i : ∀ i x, (pd i).u (r₁.val.φ i x) = ((pd i).Q.realise (b₁ i) ((κ₁_i i).hom x)).val := by
    intro i x; dsimp only [κ₁_i]; split_ifs with h
    · subst h; exact hκ₁ x
    · exact (hex_κ i).choose_spec x
  have hκ₁_i₀ : κ₁_i i₀ = κ₁ := dif_pos rfl
  -- Extract C⁰ bounds from hausdorff_implies_c0_eval
  have heval₁ := hVeval_close r₁ hr₁.1.1 hb₁_U κ₁ hκ₁
  have hmaps₁_c : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      r₁.val.u (domPt pd i₀ (trivs i₀) r₁ (b₁ i₀) hb₁_U κ₁ z (closedBall_subset_ball hReval_lt hz)) ∈
        c.source := fun z hz => (heval₁ z hz).1.2
  have hmaps₁_i : ∀ (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      (pd i).u (r₁.val.φ i (domPt pd i₀ (trivs i₀) r₁ (b₁ i₀) hb₁_U κ₁ z
        (closedBall_subset_ball hReval_lt hz))) ∈ (trivs i).W_T := fun i z hz => ((heval₁ z hz).1.1 i).2
  let v₁ : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      c (r₁.val.u (domPt pd i₀ (trivs i₀) r₁ (b₁ i₀) hb₁_U κ₁ z hz))
    else 0
  let g₁ : ∀ i : ι, ℂ → ℂ := fun i z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      (trivs i).coord ((pd i).u (r₁.val.φ i
        (domPt pd i₀ (trivs i₀) r₁ (b₁ i₀) hb₁_U κ₁ z hz)))
    else 0
  let F₁ : ℂ × E → E := rhsChart pd trivs c b₁ g₁ r₁.val.param
  have hv_c0 : ∀ z ∈ closedBall (0 : ℂ) R_eval, ‖v₁ z - v₀ z‖ < δ_c0 := fun z hz => by
    have hnorm := (heval₁ z hz).2
    have hsnd : ‖(F_eval ((fun i => r₁.val.φ i _), r₁.val.u _) -
        F_eval ((fun i => r₀.val.φ i _), r₀.val.u _)).2‖ < δ_c0 :=
      lt_of_le_of_lt (le_max_right _ _) hnorm
    dsimp only [v₁, v₀]
    rw [dif_pos (closedBall_subset_ball hReval_lt hz), dif_pos (closedBall_subset_ball hReval_lt hz)]
    exact hsnd
  have hg_c0 : ∀ i : ι, ∀ z ∈ closedBall (0 : ℂ) R_eval, ‖g₁ i z - g₀ i z‖ < δ_c0 := fun i z hz => by
    have hnorm := (heval₁ z hz).2
    have hfst : ‖(F_eval ((fun j => r₁.val.φ j _), r₁.val.u _) -
        F_eval ((fun j => r₀.val.φ j _), r₀.val.u _)).1‖ < δ_c0 :=
      lt_of_le_of_lt (le_max_left _ _) hnorm
    have hi := lt_of_le_of_lt (norm_le_pi_norm _ i) hfst
    dsimp only [g₁, g₀]
    rw [dif_pos (closedBall_subset_ball hReval_lt hz), dif_pos (closedBall_subset_ball hReval_lt hz)]
    exact hi
  -- PDE and smoothness for r₁ on ball 0 R_eval
  have hpde₁_eval := thickened_chart_pde pd i₀ trivs c hc r₁ b₁ hb₁_Ui hb₁_tgti hb₁_cbi κ₁_i hκ₁_i
    hr₁_φ_src hReval_lt.le
    (fun z hz => by simpa [hκ₁_i₀] using hmaps₁_c z (ball_subset_closedBall hz))
    (fun i z hz => by simpa [hκ₁_i₀] using hmaps₁_i i z (ball_subset_closedBall hz))
  have hv₁_sm : ContDiffOn ℝ ∞ v₁ (ball 0 R₁) := by
    have h1 := hpde₁_eval.1.mono (Metric.ball_subset_ball hR₁_lt.le)
    simpa [v₁, hκ₁_i₀] using h1
  have hF₁_sm : ContDiffOn ℝ ∞ F₁ (ball 0 R₁ ×ˢ c.target) := by
    have h1 := hpde₁_eval.2.1.mono (Set.prod_mono (Metric.ball_subset_ball hR₁_lt.le) Subset.rfl)
    simpa [F₁, g₁, hκ₁_i₀] using h1
  have hv₁_pde : ∀ z ∈ ball (0 : ℂ) R₁,
      fderiv ℝ v₁ z Complex.I - chartJ J c (v₁ z) (fderiv ℝ v₁ z 1) = F₁ (z, v₁ z) := fun z hz => by
    have h1 := hpde₁_eval.2.2.1 z (Metric.ball_subset_ball hR₁_lt.le hz)
    simpa [v₁, F₁, g₁, hκ₁_i₀] using h1
  have hg₁_diff : ∀ i : ι, DifferentiableOn ℂ (g₁ i) (ball 0 R_eval) := fun i => by
    have h1 := (transition_holomorphic pd i₀ i (trivs i₀) (trivs i) r₁ hb₁_U (hb₁_Ui i) κ₁ (κ₁_i i)
      (hκ₁_i i) hReval_lt.le (fun z hz => hmaps₁_i i z (ball_subset_closedBall hz))).1
    exact h1
  -- v₁ maps ball 0 R₁ into U_y
  have hv₁_maps_Uy : Set.MapsTo v₁ (ball 0 R₁) U_y := fun z hz => by
    rw [Metric.mem_thickening_iff]
    refine ⟨v₀ z, ⟨z, ball_subset_closedBall hz, rfl⟩, ?_⟩
    rw [dist_eq_norm]
    exact lt_of_lt_of_le (hv_c0 z (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hz)))
      (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
  -- Cauchy C⁰ → C² bounds on g₁ i - g₀ i over closedBall 0 R₁
  have hg_c2 : ∀ i : ι, ∀ z ∈ ball (0 : ℂ) R₁,
      ‖g₁ i z - g₀ i z‖ < min (ρ_w i) (δ_q i) ∧
      ‖deriv (g₁ i) z - deriv (g₀ i) z‖ < min 1 (δ_q i) ∧
      ‖deriv (deriv (g₁ i)) z - deriv (deriv (g₀ i)) z‖ < δ_q i := by
    intro i z hz
    have hδ_le_i : δ_c0 ≤ c0_req i :=
      le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ i))
    have hcauchy := holomorphic_c0_to_c2 hR₁_lt (le_of_lt hδc0_pos)
      ((hg₁_diff i).sub (hg₀_diff i))
      (fun w hw => le_of_lt (hg_c0 i w (ball_subset_closedBall hw))) z (ball_subset_closedBall hz)
    have hz_ev : z ∈ ball (0 : ℂ) R_eval := Metric.ball_subset_ball hR₁_lt.le hz
    have hd1_eq : deriv (g₁ i - g₀ i) z = deriv (g₁ i) z - deriv (g₀ i) z :=
      deriv_sub ((hg₁_diff i).differentiableAt (isOpen_ball.mem_nhds hz_ev))
        ((hg₀_diff i).differentiableAt (isOpen_ball.mem_nhds hz_ev))
    have hd1_ev : deriv (g₁ i - g₀ i) =ᶠ[𝓝 z] (fun w => deriv (g₁ i) w - deriv (g₀ i) w) :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_ev) fun w hw =>
        deriv_sub ((hg₁_diff i).differentiableAt (isOpen_ball.mem_nhds hw))
          ((hg₀_diff i).differentiableAt (isOpen_ball.mem_nhds hw))
    have hd2_eq : deriv (deriv (g₁ i - g₀ i)) z =
        deriv (deriv (g₁ i)) z - deriv (deriv (g₀ i)) z := by
      rw [hd1_ev.deriv_eq]
      exact deriv_sub
        (((hg₁_diff i).analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hz_ev))
        (((hg₀_diff i).analyticOnNhd isOpen_ball).deriv.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds hz_ev))
    refine ⟨lt_of_lt_of_le (hg_c0 i z (ball_subset_closedBall hz_ev))
        (le_trans hδ_le_i (min_le_left _ _)), ?_, ?_⟩
    · rw [← hd1_eq]
      have h1 : δ_c0 ≤ (min 1 (δ_q i)) * (R_eval - R₁) / 3 :=
        le_trans hδ_le_i (le_trans (min_le_right _ _) (min_le_left _ _))
      have hm_pos : 0 < min 1 (δ_q i) := lt_min one_pos (hδq_pos i)
      calc ‖deriv (g₁ i - g₀ i) z‖ ≤ 2 * δ_c0 / (R_eval - R₁) := hcauchy.1
        _ ≤ 2 * ((min 1 (δ_q i)) * (R_eval - R₁) / 3) / (R_eval - R₁) := by gcongr
        _ = (2 / 3 : ℝ) * min 1 (δ_q i) := by field_simp [ne_of_gt hgap]; ring
        _ < min 1 (δ_q i) := by linarith
    · rw [← hd2_eq]
      have h2 : δ_c0 ≤ (δ_q i) * (R_eval - R₁) ^ 2 / 17 :=
        le_trans hδ_le_i (le_trans (min_le_right _ _) (min_le_right _ _))
      have hdq := hδq_pos i
      calc ‖deriv (deriv (g₁ i - g₀ i)) z‖ ≤ 16 * δ_c0 / (R_eval - R₁) ^ 2 := hcauchy.2
        _ ≤ 16 * ((δ_q i) * (R_eval - R₁) ^ 2 / 17) / (R_eval - R₁) ^ 2 := by gcongr
        _ = (16 / 17 : ℝ) * δ_q i := by field_simp [ne_of_gt hgap]; ring
        _ < δ_q i := by linarith
  -- Sum pertTerm_c1_close_single over i : ι to get F₁ close to F₀ in C¹ on ball 0 R₁ ×ˢ U_y
  have hF_close : ∀ z ∈ ball (0 : ℂ) R₁, ∀ y ∈ U_y,
      ‖F₁ (z, y) - F₀ (z, y)‖ < δ_pde ∧ ‖fderiv ℝ F₁ (z, y) - fderiv ℝ F₀ (z, y)‖ < δ_pde := by
    intro z hz y hy
    have hy_Ky : y ∈ K_y := hUy_sub_Ky hy
    let t₁ : ι → ℂ × E → E := fun i p =>
      pertTerm pd i (trivs i) c (r₁.val.param i)
        ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₁ i), g₁ i p.1, deriv (g₁ i) p.1, p.2)
    let t₀ : ι → ℂ × E → E := fun i p =>
      pertTerm pd i (trivs i) c (r₀.val.param i)
        ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₀ i), g₀ i p.1, deriv (g₀ i) p.1, p.2)
    have hti : ∀ i : ι, ‖t₁ i (z, y) - t₀ i (z, y)‖ < ε_i ∧
        ‖fderiv ℝ (t₁ i) (z, y) - fderiv ℝ (t₀ i) (z, y)‖ < ε_i := fun i =>
      hsingle_i i (r₁.val.param i) (Set.mem_iInter.mp hr₁.2 i)
        ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) (b₁ i))
        (by simpa [mem_ball, dist_eq_norm] using (hb₁_all i).2)
        (g₁ i) ((hg₁_diff i).mono (Metric.ball_subset_ball hR₁_lt.le)) z hz
        (hg_c2 i z hz).1 (hg_c2 i z hz).2.1 (hg_c2 i z hz).2.2 y hy_Ky
    have hdiff_t : ∀ (i : ι) (b_cur : (pd i).Q.B) (hb_u : b_cur ∈ (trivs i).U_B)
        (hb_t : b_cur ∈ (pd i).f.target) (hb_c : b_cur ∈ (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source)
        (g_cur : ℂ → ℂ) (hg_cur : DifferentiableOn ℂ g_cur (ball 0 R₁))
        (hgm : ∀ w ∈ ball (0 : ℂ) R₁, g_cur w ∈ ball (0 : ℂ) (trivs i).R)
        (e_cur : (α i).E),
        DifferentiableAt ℝ (fun p : ℂ × E =>
          pertTerm pd i (trivs i) c e_cur
            ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) b_cur, g_cur p.1, deriv g_cur p.1, p.2))
          (z, y) := by
      intro i b_cur hb_u hb_t hb_c g_cur hg_cur hgm e_cur
      have hcd_g : ContDiffOn ℝ ∞ g_cur (ball 0 R₁) := (hg_cur.contDiffOn isOpen_ball).restrict_scalars ℝ
      have hcd_dg : ContDiffOn ℝ ∞ (deriv g_cur) (ball 0 R₁) :=
        ((hg_cur.contDiffOn isOpen_ball (n := ω)).deriv_of_isOpen isOpen_ball (m := ∞) (by simp)).restrict_scalars ℝ
      have harg : ContDiffOn ℝ ∞ (fun p : ℂ × E =>
          ((chartAt (BaseModel g (n + (α i).r)) (pd i).b₀) b_cur, g_cur p.1, deriv g_cur p.1, p.2))
          (ball 0 R₁ ×ˢ c.target) :=
        contDiffOn_const.prod ((hcd_g.comp contDiffOn_fst fun p hp => hp.1).prod
          ((hcd_dg.comp contDiffOn_fst fun p hp => hp.1).prod contDiffOn_snd))
      have hcomp := (pertTerm_contDiffOn pd i (trivs i) c hc e_cur).comp harg (fun p hp => by
        refine ⟨⟨(chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).map_source hb_c, ?_⟩,
          hgm p.1 hp.1, trivial, hp.2⟩
        rw [mem_preimage, (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).left_inv hb_c]
        exact ⟨hb_u, hb_t⟩)
      exact (hcomp.differentiableOn (by simp) (z, y) ⟨hz, hUy_sub_tgt hy⟩).differentiableAt
        ((isOpen_ball.prod c.open_target).mem_nhds ⟨hz, hUy_sub_tgt hy⟩)
    have hcard_lt : (Fintype.card ι : ℝ) * ε_i < δ_pde := by
      have hlt : (Fintype.card ι : ℝ) < N_ι := by dsimp only [N_ι]; linarith
      calc (Fintype.card ι : ℝ) * ε_i < N_ι * (δ_pde / N_ι) :=
            mul_lt_mul_of_pos_right hlt hεi_pos
        _ = δ_pde := mul_div_cancel₀ δ_pde (ne_of_gt hNι_pos)
    constructor
    · change ‖∑ i : ι, t₁ i (z, y) - ∑ i : ι, t₀ i (z, y)‖ < δ_pde
      rw [← Finset.sum_sub_distrib]
      calc ‖∑ i : ι, (t₁ i (z, y) - t₀ i (z, y))‖
          ≤ ∑ i : ι, ‖t₁ i (z, y) - t₀ i (z, y)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, ε_i := Finset.sum_le_sum fun i _ => le_of_lt (hti i).1
        _ = (Fintype.card ι : ℝ) * ε_i := by simp
        _ < δ_pde := hcard_lt
    · have hfd1 : fderiv ℝ F₁ (z, y) = ∑ i : ι, fderiv ℝ (t₁ i) (z, y) := by
        have hhas : HasFDerivAt (fun p => ∑ i : ι, t₁ i p) (∑ i : ι, fderiv ℝ (t₁ i) (z, y)) (z, y) :=
          HasFDerivAt.sum fun i _ => (hdiff_t i (b₁ i) (hb₁_Ui i) (hb₁_tgti i) (hb₁_cbi i) (g₁ i)
            ((hg₁_diff i).mono (Metric.ball_subset_ball hR₁_lt.le))
            (fun w hw => by
              have hw_ev : w ∈ closedBall (0 : ℂ) R_eval :=
                ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hw)
              dsimp only [g₁]; rw [dif_pos (closedBall_subset_ball hReval_lt hw_ev)]
              exact (trivs i).W_T_coord _ (hmaps₁_i i w hw_ev))
            (r₁.val.param i)).hasFDerivAt
        exact hhas.fderiv
      have hfd0 : fderiv ℝ F₀ (z, y) = ∑ i : ι, fderiv ℝ (t₀ i) (z, y) := by
        have hhas : HasFDerivAt (fun p => ∑ i : ι, t₀ i p) (∑ i : ι, fderiv ℝ (t₀ i) (z, y)) (z, y) :=
          HasFDerivAt.sum fun i _ => (hdiff_t i (b₀ i) (hb₀_U i) (hb₀_tgt i) (hb₀_cb i) (g₀ i)
            ((hg₀_diff i).mono (Metric.ball_subset_ball hR₁_lt.le))
            (fun w hw => by
              have hw_ev : w ∈ closedBall (0 : ℂ) R_eval :=
                ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hw)
              dsimp only [g₀]; rw [dif_pos (closedBall_subset_ball hReval_lt hw_ev)]
              exact (trivs i).W_T_coord _ (hmaps₀_i i w hw_ev))
            (r₀.val.param i)).hasFDerivAt
        exact hhas.fderiv
      rw [hfd1, hfd0, ← Finset.sum_sub_distrib]
      calc ‖∑ i : ι, (fderiv ℝ (t₁ i) (z, y) - fderiv ℝ (t₀ i) (z, y))‖
          ≤ ∑ i : ι, ‖fderiv ℝ (t₁ i) (z, y) - fderiv ℝ (t₀ i) (z, y)‖ := norm_sum_le _ _
        _ ≤ ∑ _i : ι, ε_i := Finset.sum_le_sum fun i _ => le_of_lt (hti i).2
        _ = (Fintype.card ι : ℝ) * ε_i := by simp
        _ < δ_pde := hcard_lt
  have hv_c1 : ∀ z ∈ ball (0 : ℂ) R₂, ‖fderiv ℝ v₁ z - fderiv ℝ v₀ z‖ < ε :=
    hδpde v₁ F₁ hv₁_maps_Uy hv₁_sm (hF₁_sm.mono (Set.prod_mono Subset.rfl hUy_sub_tgt)) hv₁_pde
      (fun z hz => lt_of_lt_of_le (hv_c0 z (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hz)))
        (le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
      hF_close
  refine ⟨hmaps₁_c, hmaps₁_i, hv₁_sm, fun z hz => ⟨?_, hv_c1 z hz⟩⟩
  exact lt_of_lt_of_le
    (hv_c0 z (ball_subset_closedBall (Metric.ball_subset_ball (lt_trans hR₂_lt hR₁_lt).le hz)))
    (le_trans (min_le_left _ _) (min_le_left _ _))

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PerturbedC1
end
