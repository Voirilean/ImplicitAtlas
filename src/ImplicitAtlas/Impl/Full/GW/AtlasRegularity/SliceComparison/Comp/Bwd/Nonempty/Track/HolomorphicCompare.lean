import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.CauchyBounds

/-!
# Holomorphic Transition Maps and Hausdorff-to-`C⁰` Convergence

1. `hausdorff_implies_c0_eval`: General Hausdorff-to-`C⁰` lemma for any continuous map on an open
   subset of `(∀ i, (α i).C) × X` into a normed space, simultaneously yielding `C⁰`-closeness of
   both target chart coordinates `c (r.val.u ·)` and fibre transition coordinates `triv_i.coord`.
2. `transition_holomorphic`: Proves that the fibre-to-fibre transition map
   `z ↦ triv_i.coord ((pd i).u (r.val.φ i (domPt ... z)))` is complex-differentiable on `ball 0 R₁`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare

section DomainEval

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {g n : ℕ} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Point of `r.val.domain.curve.C` corresponding to `z ∈ ball 0 triv₀.R` via `κ` and `triv₀`. -/
def domPt {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    {p₀ : (pd i₀).Q.T} (triv₀ : LocalFibreTriv (pd i₀).Q (pd i₀).b₀ p₀)
    (r : StableThickened J β α) (b : (pd i₀).Q.B) (hb : b ∈ triv₀.U_B)
    (κ : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj b).val))
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) triv₀.R) : r.val.domain.curve.C :=
  κ.hom.symm (((pd i₀).Q.realise b).symm ⟨triv₀.Φ (b, z), triv₀.Φ_proj b hb z hz⟩)

lemma u_φ_domPt {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    {p₀ : (pd i₀).Q.T} (triv₀ : LocalFibreTriv (pd i₀).Q (pd i₀).b₀ p₀)
    {r : StableThickened J β α} {b : (pd i₀).Q.B} (hb : b ∈ triv₀.U_B)
    (κ : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj b).val))
    (hκ : ∀ x, (pd i₀).u (r.val.φ i₀ x) = ((pd i₀).Q.realise b (κ.hom x)).val)
    (z : ℂ) (hz : z ∈ ball (0 : ℂ) triv₀.R) :
    (pd i₀).u (r.val.φ i₀ (domPt pd i₀ triv₀ r b hb κ z hz)) = triv₀.Φ (b, z) := by
  rw [hκ, domPt, κ.hom.apply_symm_apply, ((pd i₀).Q.realise b).apply_symm_apply]

lemma φ_injective (r : StableThickened J β α) (i : ι) :
    Function.Injective (r.val.φ i) := by
  obtain ⟨_, m, _, ι_r, hφ⟩ := r.val.identifies i
  intro x₁ x₂ h
  rw [hφ x₁, hφ x₂] at h
  exact ι_r.hom.injective (((α i).family.realise m).injective (Subtype.ext h))

lemma t2Space_curve_of_graphMetric (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    (a : StableThickened J β α) (i₀ : ι) : T2Space ((α i₀).C) := by
  let w₀ : a.val.domain.curve.C := Classical.choice (domain_nonempty a.val)
  let emb : (α i₀).C → (∀ i : ι, (α i).C) × X :=
    fun c => (Function.update (fun i => a.val.φ i w₀) i₀ c, a.val.u w₀)
  have hinj : Function.Injective emb := by
    intro c₁ c₂ h
    have h1 := congrArg (fun p => p.1 i₀) h
    simpa [emb] using h1
  have hcont_prod : @Continuous ((α i₀).C) ((∀ i : ι, (α i).C) × X) _ (@instTopologicalSpaceProd _ _ _ _) emb := by
    refine Continuous.prod_mk ?_ continuous_const
    rw [continuous_pi_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; simpa [emb] using continuous_id
    · simpa [emb, Function.update_of_ne hi] using continuous_const
  have hT2_prod : @T2Space ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _) := by
    letI : MetricSpace ((∀ i : ι, (α i).C) × X) := gm.metric
    have hT2_m : @T2Space _ gm.metric.toUniformSpace.toTopologicalSpace := inferInstance
    rw [gm.compatible] at hT2_m
    exact hT2_m
  refine ⟨fun x y hxy => ?_⟩
  have hne : emb x ≠ emb y := fun h => hxy (hinj h)
  obtain ⟨U, V, hU, hV, hxU, hyV, hdisj⟩ :=
    @t2_separation _ (@instTopologicalSpaceProd _ _ _ _) hT2_prod _ _ hne
  exact ⟨emb ⁻¹' U, emb ⁻¹' V, hU.preimage hcont_prod, hV.preimage hcont_prod, hxU, hyV,
    hdisj.preimage emb⟩

/-- General Hausdorff-to-`C⁰` stability lemma: if `F : ((∀ i, (α i).C) × X) → Y` is continuous on an
open set `O_F` containing the graph image of `r₀` over `closedBall 0 r`, then for every `r₁` in an
open neighborhood `V_eval ∋ r₀.classOf` in `thickenedTopology gm`, the graph image of `r₁` over
`closedBall 0 r` stays in `O_F` and its `F`-values stay within `ε` of `r₀`'s. -/
theorem hausdorff_implies_c0_eval
    (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    {p₀ : (pd i₀).Q.T} (triv₀ : LocalFibreTriv (pd i₀).Q (pd i₀).b₀ p₀)
    (r₀ : StableThickened J β α) (hr₀_V : r₀.classOf ∈ V_patch pd)
    (hb₀ : baseMap pd i₀ r₀.classOf ∈ triv₀.U_B)
    (κ₀ : MarkedCurve.Iso r₀.val.domain
      (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r₀.classOf)).val))
    (hκ₀ : ∀ x, (pd i₀).u (r₀.val.φ i₀ x) =
      ((pd i₀).Q.realise (baseMap pd i₀ r₀.classOf) (κ₀.hom x)).val)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < triv₀.R)
    {Y : Type} [NormedAddCommGroup Y]
    (O_F : Set ((∀ i : ι, (α i).C) × X))
    (hOF_open : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _) O_F)
    (F : ((∀ i : ι, (α i).C) × X) → Y)
    (hF_cont : @ContinuousOn _ _ (@instTopologicalSpaceProd _ _ _ _) _ F O_F)
    (hmaps₀ : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r),
      let w := domPt pd i₀ triv₀ r₀ (baseMap pd i₀ r₀.classOf) hb₀ κ₀ z (closedBall_subset_ball hr_lt hz)
      ((fun i => r₀.val.φ i w), r₀.val.u w) ∈ O_F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ V_eval : Set (ThickenedMapSpace J β α),
      @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V_eval ∧
      r₀.classOf ∈ V_eval ∧ V_eval ⊆ V_patch pd ∧
      (∀ y ∈ V_eval, baseMap pd i₀ y ∈ triv₀.U_B) ∧
      ∀ (r₁ : StableThickened J β α) (hr₁ : r₁.classOf ∈ V_eval)
        (hb₁ : baseMap pd i₀ r₁.classOf ∈ triv₀.U_B)
        (κ₁ : MarkedCurve.Iso r₁.val.domain
          (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r₁.classOf)).val)),
        (∀ x, (pd i₀).u (r₁.val.φ i₀ x) =
          ((pd i₀).Q.realise (baseMap pd i₀ r₁.classOf) (κ₁.hom x)).val) →
        ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) r),
          let w₀ := domPt pd i₀ triv₀ r₀ (baseMap pd i₀ r₀.classOf) hb₀ κ₀ z (closedBall_subset_ball hr_lt hz)
          let w₁ := domPt pd i₀ triv₀ r₁ (baseMap pd i₀ r₁.classOf) hb₁ κ₁ z (closedBall_subset_ball hr_lt hz)
          ((fun i => r₁.val.φ i w₁), r₁.val.u w₁) ∈ O_F ∧
          ‖F ((fun i => r₁.val.φ i w₁), r₁.val.u w₁) - F ((fun i => r₀.val.φ i w₀), r₀.val.u w₀)‖ < ε := by
  letI : T2Space ((α i₀).C) := t2Space_curve_of_graphMetric gm a i₀
  let b₀ := baseMap pd i₀ r₀.classOf
  let K : Set ℂ := closedBall (0 : ℂ) r
  have hK_sub : K ⊆ ball (0 : ℂ) triv₀.R := closedBall_subset_ball hr_lt
  let e₀ : r₀.val.domain.curve.C → (∀ i : ι, (α i).C) × X :=
    fun w => ((fun i => r₀.val.φ i w), r₀.val.u w)
  have he₀_cont_prod : @Continuous _ _ _ (@instTopologicalSpaceProd _ _ _ _) e₀ := by
    refine Continuous.prod_mk ?_ ?_
    · refine continuous_pi fun i => ?_
      exact r₀.val.domain.curve.isQuotientMap.continuous_iff.mpr
        (r₀.val.identifies i).contMDiff_comp.continuous
    · exact r₀.val.domain.curve.isQuotientMap.continuous_iff.mpr r₀.val.smooth.continuous
  let q₀ : ℂ → (∀ i : ι, (α i).C) × X := fun z =>
    if hz : z ∈ ball (0 : ℂ) triv₀.R then e₀ (domPt pd i₀ triv₀ r₀ b₀ hb₀ κ₀ z hz)
    else e₀ (Classical.choice (domain_nonempty r₀.val))
  have hκ₀_symm_cont : Continuous κ₀.hom.symm := by
    rw [((pd i₀).Q.obj b₀).val.curve.isQuotientMap.continuous_iff]
    have hcomp : κ₀.hom.symm ∘ ((pd i₀).Q.obj b₀).val.curve.ν =
        r₀.val.domain.curve.ν ∘ κ₀.lift.symm := by
      funext w
      apply κ₀.hom.injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [κ₀.hom_ν, κ₀.lift.apply_symm_apply]
      rfl
    change Continuous (κ₀.hom.symm ∘ ((pd i₀).Q.obj b₀).val.curve.ν)
    rw [hcomp]
    exact r₀.val.domain.curve.isQuotientMap.continuous.comp κ₀.lift.symm.contMDiff.continuous
  have hq₀_cont : @ContinuousOn ℂ ((∀ i : ι, (α i).C) × X) _ (@instTopologicalSpaceProd _ _ _ _) q₀ K := by
    have h1 : ContinuousOn (fun z : ℂ => triv₀.Φ (b₀, z)) K :=
      triv₀.Φ_cont.comp (continuousOn_const.prod continuousOn_id) (fun z hz => ⟨hb₀, hK_sub hz⟩)
    have h2 : Continuous (fun z : K =>
        (⟨triv₀.Φ (b₀, z.1), triv₀.Φ_proj b₀ hb₀ z.1 (hK_sub z.2)⟩ : (pd i₀).Q.F.fibre b₀)) :=
      Continuous.subtype_mk (continuousOn_iff_continuous_restrict.mp h1) _
    have h3 : Continuous (fun z : K => domPt pd i₀ triv₀ r₀ b₀ hb₀ κ₀ z.1 (hK_sub z.2)) :=
      hκ₀_symm_cont.comp (((pd i₀).Q.realise b₀).symm.continuous.comp h2)
    have h4 : @Continuous K ((∀ i : ι, (α i).C) × X) _ (@instTopologicalSpaceProd _ _ _ _)
        (fun z : K => e₀ (domPt pd i₀ triv₀ r₀ b₀ hb₀ κ₀ z.1 (hK_sub z.2))) :=
      he₀_cont_prod.comp h3
    rw [@continuousOn_iff_continuous_restrict _ _ _ (@instTopologicalSpaceProd _ _ _ _)]
    exact h4.congr fun z => by dsimp only [Set.restrict, q₀]; rw [dif_pos (hK_sub z.2)]
  have hloc : ∀ z ∈ K,
      ∃ (U_z : Set (pd i₀).Q.B) (B_z : Set ℂ) (δ_z : ℝ),
        IsOpen U_z ∧ b₀ ∈ U_z ∧ U_z ⊆ triv₀.U_B ∧ IsOpen B_z ∧ z ∈ B_z ∧ 0 < δ_z ∧
        ∀ (r₁ : StableThickened J β α),
          r₁.classOf ∈ V_patch pd →
          baseMap pd i₀ r₁.classOf ∈ U_z →
          gm.hausdorffEdist r₁.val.image r₀.val.image < ENNReal.ofReal δ_z →
          ∀ (hb₁ : baseMap pd i₀ r₁.classOf ∈ triv₀.U_B)
            (κ₁ : MarkedCurve.Iso r₁.val.domain
              (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r₁.classOf)).val)),
            (∀ x, (pd i₀).u (r₁.val.φ i₀ x) =
              ((pd i₀).Q.realise (baseMap pd i₀ r₁.classOf) (κ₁.hom x)).val) →
            ∀ (z' : ℂ) (hz' : z' ∈ B_z ∩ K),
              let w₁ := domPt pd i₀ triv₀ r₁ (baseMap pd i₀ r₁.classOf) hb₁ κ₁ z' (hK_sub hz'.2)
              ((fun i => r₁.val.φ i w₁), r₁.val.u w₁) ∈ O_F ∧
              ‖F ((fun i => r₁.val.φ i w₁), r₁.val.u w₁) - F (q₀ z')‖ < ε := by
    intro z hz
    let w_z := domPt pd i₀ triv₀ r₀ b₀ hb₀ κ₀ z (hK_sub hz)
    let p_z := e₀ w_z
    have hp_z_OF : p_z ∈ O_F := hmaps₀ z hz
    let W_z : Set ((∀ i : ι, (α i).C) × X) := O_F ∩ F ⁻¹' ball (F p_z) (ε / 2)
    have hWz_open_prod : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _) W_z :=
      @ContinuousOn.isOpen_inter_preimage _ _ (@instTopologicalSpaceProd _ _ _ _) _ F O_F _
        hF_cont hOF_open isOpen_ball
    have hWz_open_gm : @IsOpen ((∀ i : ι, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace W_z := by
      rw [gm.compatible]; exact hWz_open_prod
    have he₀_cont_gm : @Continuous r₀.val.domain.curve.C ((∀ i : ι, (α i).C) × X) _
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace e₀ := by
      rw [gm.compatible]; exact he₀_cont_prod
    letI : MetricSpace ((∀ i : ι, (α i).C) × X) := gm.metric
    obtain ⟨δ₁, hδ₁_pos, hball₁⟩ :=
      Metric.isOpen_iff.mp hWz_open_gm p_z ⟨hp_z_OF, mem_ball_self (half_pos hε)⟩
    let K_out : Set r₀.val.domain.curve.C := (e₀ ⁻¹' Metric.ball p_z (δ₁ / 2))ᶜ
    have hball_open_prod : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _)
        (Metric.ball p_z (δ₁ / 2)) := by
      have h := @Metric.isOpen_ball _ gm.metric.toPseudoMetricSpace p_z (δ₁ / 2)
      rwa [gm.compatible] at h
    haveI : CompactSpace r₀.val.domain.curve.surface.carrier := r₀.val.domain.curve.surface.compact
    haveI : CompactSpace r₀.val.domain.curve.C := ⟨by
      rw [← Set.range_eq_univ.mpr r₀.val.domain.curve.isQuotientMap.surjective]
      exact isCompact_range r₀.val.domain.curve.isQuotientMap.continuous⟩
    have hKout_comp : IsCompact K_out :=
      (hball_open_prod.preimage he₀_cont_prod).isClosed_compl.isCompact
    let S_out : Set ((∀ i : ι, (α i).C) × X) := e₀ '' K_out
    have hSout_comp : @IsCompact _ (@instTopologicalSpaceProd _ _ _ _) S_out :=
      hKout_comp.image he₀_cont_prod
    have hsep : ∀ q ∈ S_out, ∃ (N_q M_q : Set ((α i₀).C)) (r_q : ℝ),
        IsOpen N_q ∧ IsOpen M_q ∧ p_z.1 i₀ ∈ N_q ∧ q.1 i₀ ∈ M_q ∧ Disjoint N_q M_q ∧
        0 < r_q ∧ Metric.ball q (2 * r_q) ⊆ (fun p : (∀ i : ι, (α i).C) × X => p.1 i₀) ⁻¹' M_q := by
      rintro q ⟨w, hw_out, rfl⟩
      have hne : p_z.1 i₀ ≠ (e₀ w).1 i₀ := by
        intro heq
        have hw_eq : w_z = w := φ_injective r₀ i₀ heq
        apply hw_out
        show e₀ w ∈ Metric.ball p_z (δ₁ / 2)
        rw [← hw_eq, mem_ball, dist_self]
        exact half_pos hδ₁_pos
      obtain ⟨N_q, M_q, hNq, hMq, hpNq, hqMq, hdisj⟩ := t2_separation hne
      have hMq_open_prod : @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _)
          ((fun p : (∀ i : ι, (α i).C) × X => p.1 i₀) ⁻¹' M_q) :=
        hMq.preimage ((continuous_apply i₀).comp continuous_fst)
      have hMq_open_gm : @IsOpen ((∀ i : ι, (α i).C) × X)
          gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
          ((fun p : (∀ i : ι, (α i).C) × X => p.1 i₀) ⁻¹' M_q) := by
        rw [gm.compatible]; exact hMq_open_prod
      obtain ⟨r_q, hrq_pos, hrq_sub⟩ := Metric.isOpen_iff.mp hMq_open_gm (e₀ w) hqMq
      exact ⟨N_q, M_q, r_q / 2, hNq, hMq, hpNq, hqMq, hdisj, half_pos hrq_pos,
        by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hrq_sub⟩
    choose N_q M_q r_q hNq_open hMq_open hp_Nq hq_Mq hdisj hrq_pos hrq_sub using
      fun q : S_out => hsep q.1 q.2
    have hball_q_open : ∀ q : S_out,
        @IsOpen ((∀ i : ι, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _) (Metric.ball q.1 (r_q q)) :=
      fun q => by
        have h := @Metric.isOpen_ball _ gm.metric.toPseudoMetricSpace q.1 (r_q q)
        rwa [gm.compatible] at h
    obtain ⟨F_fin, hF_cov⟩ := hSout_comp.elim_finite_subcover
      (fun q : S_out => Metric.ball q.1 (r_q q)) hball_q_open
      (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, mem_ball_self (hrq_pos ⟨q, hq⟩)⟩)
    let N_fin : Set ((α i₀).C) := ⋂ q ∈ F_fin, N_q q
    have hNfin_open : IsOpen N_fin := isOpen_biInter_finset fun q _ => hNq_open q
    have hpz_Nfin : p_z.1 i₀ ∈ N_fin := Set.mem_iInter₂.mpr fun q _ => hp_Nq q
    have hT_open : IsOpen ((pd i₀).u.target ∩ (pd i₀).u.symm ⁻¹' N_fin) :=
      (pd i₀).u.continuousOn_symm.isOpen_inter_preimage (pd i₀).u.open_target hNfin_open
    have hpz_src : p_z.1 i₀ ∈ (pd i₀).u.source := hr₀_V p_z ⟨w_z, rfl⟩ i₀
    have hΦ_mem_T : triv₀.Φ (b₀, z) ∈ (pd i₀).u.target ∩ (pd i₀).u.symm ⁻¹' N_fin := by
      have heq : triv₀.Φ (b₀, z) = (pd i₀).u (p_z.1 i₀) :=
        (u_φ_domPt pd i₀ triv₀ hb₀ κ₀ hκ₀ z (hK_sub hz)).symm
      rw [heq]
      exact ⟨(pd i₀).u.map_source hpz_src, by simpa [(pd i₀).u.left_inv hpz_src] using hpz_Nfin⟩
    have hΦ_open : IsOpen ((triv₀.U_B ×ˢ ball (0 : ℂ) triv₀.R) ∩
        triv₀.Φ ⁻¹' ((pd i₀).u.target ∩ (pd i₀).u.symm ⁻¹' N_fin)) :=
      triv₀.Φ_cont.isOpen_inter_preimage (triv₀.U_B_open.prod isOpen_ball) hT_open
    obtain ⟨U_z, B₁, hUz_open, hB₁_open, hb₀_Uz, hz_B₁, hUB_sub⟩ :=
      isOpen_prod_iff.mp hΦ_open b₀ z ⟨⟨hb₀, hK_sub hz⟩, hΦ_mem_T⟩
    have hFq₀_cont : ContinuousOn (fun z' => F (q₀ z')) K :=
      hF_cont.comp hq₀_cont (fun z' hz' => by
        dsimp only [q₀]; rw [dif_pos (hK_sub hz')]; exact hmaps₀ z' hz')
    obtain ⟨B₂, hB₂_open, hB₂_eq⟩ := isOpen_induced_iff.mp
      ((continuousOn_iff_continuous_restrict.mp hFq₀_cont).isOpen_preimage
        (ball (F p_z) (ε / 2)) isOpen_ball)
    have hz_B₂ : z ∈ B₂ := by
      have : (⟨z, hz⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' B₂ := by
        rw [hB₂_eq, mem_preimage, mem_ball]
        change dist (F (q₀ z)) (F p_z) < ε / 2
        have hqz : q₀ z = p_z := by dsimp only [q₀]; rw [dif_pos (hK_sub hz)]
        rw [hqz, dist_self]; exact half_pos hε
      exact this
    let δ_z : ℝ :=
      if hne : F_fin.Nonempty then min (δ₁ / 2) (F_fin.inf' hne r_q) else δ₁ / 2
    have hδz_pos : 0 < δ_z := by
      dsimp only [δ_z]
      split_ifs with hne
      · exact lt_min (half_pos hδ₁_pos) ((Finset.lt_inf'_iff hne).mpr fun q _ => hrq_pos q)
      · exact half_pos hδ₁_pos
    have hδz_le_half : δ_z ≤ δ₁ / 2 := by
      dsimp only [δ_z]; split_ifs; exact min_le_left _ _; exact le_rfl
    have hδz_le_rq : ∀ q ∈ F_fin, δ_z ≤ r_q q := by
      intro q hq
      have hne : F_fin.Nonempty := ⟨q, hq⟩
      dsimp only [δ_z]; rw [dif_pos hne]
      exact le_trans (min_le_right _ _) (Finset.inf'_le _ hq)
    refine ⟨U_z, B₁ ∩ B₂, δ_z, hUz_open, hb₀_Uz,
      fun b hb => (hUB_sub (show (b, z) ∈ U_z ×ˢ B₁ from ⟨hb, hz_B₁⟩)).1.1,
      hB₁_open.inter hB₂_open, ⟨hz_B₁, hz_B₂⟩, hδz_pos, ?_⟩
    intro r₁ hr₁_V hr₁_Uz hhd hb₁ κ₁ hκ₁ z' ⟨hz'B, hz'K⟩
    let w₁ := domPt pd i₀ triv₀ r₁ (baseMap pd i₀ r₁.classOf) hb₁ κ₁ z' (hK_sub hz'K)
    let q₁ : (∀ i : ι, (α i).C) × X := ((fun i => r₁.val.φ i w₁), r₁.val.u w₁)
    have hq₁_mem : q₁ ∈ r₁.val.image := ⟨w₁, rfl⟩
    have hinf_lt : EMetric.infEdist q₁ r₀.val.image < ENNReal.ofReal δ_z :=
      lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hq₁_mem) hhd
    obtain ⟨q₂, ⟨w₂, rfl⟩, hdist_lt⟩ := EMetric.infEdist_lt_iff.mp hinf_lt
    have hdist_r : dist q₁ (e₀ w₂) < δ_z := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδz_pos] at hdist_lt
    have hq₁_Nfin : q₁.1 i₀ ∈ N_fin := by
      have hT := (hUB_sub (show (baseMap pd i₀ r₁.classOf, z') ∈ U_z ×ˢ B₁ from ⟨hr₁_Uz, hz'B.1⟩)).2
      have hu_eq : (pd i₀).u (q₁.1 i₀) = triv₀.Φ (baseMap pd i₀ r₁.classOf, z') :=
        u_φ_domPt pd i₀ triv₀ hb₁ κ₁ hκ₁ z' (hK_sub hz'K)
      have hq₁_src : q₁.1 i₀ ∈ (pd i₀).u.source := hr₁_V q₁ hq₁_mem i₀
      have hsymm : (pd i₀).u.symm (triv₀.Φ (baseMap pd i₀ r₁.classOf, z')) = q₁.1 i₀ := by
        rw [← hu_eq, (pd i₀).u.left_inv hq₁_src]
      rw [← hsymm]
      exact hT.2
    have hw₂_ball : dist (e₀ w₂) p_z < δ₁ / 2 := by
      by_contra hnot
      have hw₂_out : w₂ ∈ K_out := hnot
      have hew₂_Sout : e₀ w₂ ∈ S_out := ⟨w₂, hw₂_out, rfl⟩
      obtain ⟨q, hqF, hq_ball⟩ := Set.mem_iUnion₂.mp (hF_cov hew₂_Sout)
      have hq₁_2rq : dist q₁ q.1 < 2 * r_q q := by
        calc dist q₁ q.1 ≤ dist q₁ (e₀ w₂) + dist (e₀ w₂) q.1 := dist_triangle _ _ _
          _ < δ_z + r_q q := add_lt_add hdist_r hq_ball
          _ ≤ r_q q + r_q q := add_le_add_right (hδz_le_rq q hqF) _
          _ = 2 * r_q q := by ring
      have hq₁_Mq : q₁.1 i₀ ∈ M_q q := hrq_sub q hq₁_2rq
      have hq₁_Nq : q₁.1 i₀ ∈ N_q q := Set.mem_iInter₂.mp hq₁_Nfin q hqF
      exact Set.disjoint_left.mp (hdisj q) hq₁_Nq hq₁_Mq
    have hq₁_ball : dist q₁ p_z < δ₁ := by
      calc dist q₁ p_z ≤ dist q₁ (e₀ w₂) + dist (e₀ w₂) p_z := dist_triangle _ _ _
        _ < δ_z + δ₁ / 2 := add_lt_add hdist_r hw₂_ball
        _ ≤ δ₁ / 2 + δ₁ / 2 := add_le_add_right hδz_le_half _
        _ = δ₁ := add_halves δ₁
    have hq₁_Wz : q₁ ∈ W_z := hball₁ hq₁_ball
    have hFq₀_ball : dist (F (q₀ z')) (F p_z) < ε / 2 := by
      have : (⟨z', hz'K⟩ : K) ∈ (Subtype.val : K → ℂ) ⁻¹' B₂ := hz'B.2
      rwa [hB₂_eq, mem_preimage, mem_ball] at this
    refine ⟨hq₁_Wz.1, ?_⟩
    rw [← dist_eq_norm]
    calc dist (F q₁) (F (q₀ z'))
        ≤ dist (F q₁) (F p_z) + dist (F p_z) (F (q₀ z')) := dist_triangle _ _ _
      _ = dist (F q₁) (F p_z) + dist (F (q₀ z')) (F p_z) := by rw [dist_comm (F p_z)]
      _ < ε / 2 + ε / 2 := add_lt_add hq₁_Wz.2 hFq₀_ball
      _ = ε := add_halves ε
  choose U_z B_z δ_z hUz_open hb₀_Uz hUz_sub hBz_open hz_Bz hδz_pos hstep using
    fun z : K => hloc z.1 z.2
  obtain ⟨S_fin, hS_cov⟩ := (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover
    (fun z : K => B_z z) (fun z => hBz_open z)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, hz_Bz ⟨z, hz⟩⟩)
  have hS_ne : S_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hS_cov (mem_closedBall_self (le_of_lt hr_pos)); simp [h] at this
  let U_B' : Set (pd i₀).Q.B := triv₀.U_B ∩ ⋂ z ∈ S_fin, U_z z
  have hUB'_open : IsOpen U_B' :=
    triv₀.U_B_open.inter (isOpen_biInter_finset fun z _ => hUz_open z)
  have hb₀_UB' : b₀ ∈ U_B' := ⟨hb₀, Set.mem_iInter₂.mpr fun z _ => hb₀_Uz z⟩
  let δ : ℝ := S_fin.inf' hS_ne δ_z
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS_ne).mpr fun z _ => hδz_pos z
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  let V_eval : Set (ThickenedMapSpace J β α) :=
    (V_patch pd ∩ baseMap pd i₀ ⁻¹' U_B') ∩
      (imageOf ⁻¹' {S | gm.hausdorffEdist S r₀.val.image < ENNReal.ofReal δ})
  have hV_open : IsOpen V_eval :=
    ((continuousOn_baseMap gm pd i₀).isOpen_inter_preimage (isOpen_V_patch gm pd) hUB'_open).inter
      (isOpen_hausdorff_ball gm r₀.val.image δ)
  have hr₀_mem : r₀.classOf ∈ V_eval := by
    refine ⟨⟨hr₀_V, hb₀_UB'⟩, ?_⟩
    change gm.hausdorffEdist r₀.val.image r₀.val.image < ENNReal.ofReal δ
    letI : MetricSpace ((∀ i : ι, (α i).C) × X) := gm.metric
    rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
    exact ENNReal.ofReal_pos.mpr hδ_pos
  refine ⟨V_eval, hV_open, hr₀_mem, fun y hy => hy.1.1, fun y hy => hy.1.2.1, ?_⟩
  intro r₁ hr₁ hb₁ κ₁ hκ₁ z' hz'K
  obtain ⟨z, hzS, hz'Bz⟩ := Set.mem_iUnion₂.mp (hS_cov hz'K)
  have hhd_z : gm.hausdorffEdist r₁.val.image r₀.val.image < ENNReal.ofReal (δ_z z) :=
    lt_of_lt_of_le hr₁.2 (ENNReal.ofReal_le_ofReal (Finset.inf'_le _ hzS))
  have hres := hstep z r₁ hr₁.1.1 (Set.mem_iInter₂.mp hr₁.1.2.2 z hzS) hhd_z hb₁ κ₁ hκ₁ z' ⟨hz'Bz, hz'K⟩
  dsimp only [q₀] at hres
  rw [dif_pos (hK_sub hz'K)] at hres
  exact hres

/-- Holomorphic transition between two local fibre trivializations `(pd i₀, triv₀)` and
`(pd i, triv_i)` on `ball 0 R₁`. -/
lemma transition_holomorphic
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ i : ι)
    {p₀ : (pd i₀).Q.T} (triv₀ : LocalFibreTriv (pd i₀).Q (pd i₀).b₀ p₀)
    {p_i : (pd i).Q.T} (triv_i : LocalFibreTriv (pd i).Q (pd i).b₀ p_i)
    (r : StableThickened J β α)
    {b₀ : (pd i₀).Q.B} (hb₀ : b₀ ∈ triv₀.U_B)
    {b_i : (pd i).Q.B} (_hb_i : b_i ∈ triv_i.U_B)
    (κ₀ : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj b₀).val))
    (κ_i : MarkedCurve.Iso r.val.domain (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj b_i).val))
    (hκ_i : ∀ x, (pd i).u (r.val.φ i x) = ((pd i).Q.realise b_i (κ_i.hom x)).val)
    {R₁ : ℝ} (hR₁_le : R₁ ≤ triv₀.R)
    (hmaps_i : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      (pd i).u (r.val.φ i (domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z (Metric.ball_subset_ball hR₁_le hz))) ∈ triv_i.W_T) :
    let g : ℂ → ℂ := fun z =>
      if hz : z ∈ ball (0 : ℂ) triv₀.R then
        triv_i.coord ((pd i).u (r.val.φ i (domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz)))
      else 0
    DifferentiableOn ℂ g (ball (0 : ℂ) R₁) ∧
    ∃ η₀ : ℂ → r.val.domain.curve.surface.carrier,
      ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω η₀ (ball (0 : ℂ) triv₀.R) ∧
      (∀ z ∈ ball (0 : ℂ) triv₀.R, Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z)) ∧
      (∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) triv₀.R),
        r.val.domain.curve.ν (η₀ z) = domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz) := by
  obtain ⟨ψ₀, hψ₀_val, hψ₀_hol, hψ₀_surj⟩ := triv₀.lift_norm_hol (pd i₀).hQ hb₀
  let η₀ : ℂ → r.val.domain.curve.surface.carrier :=
    fun z => κ₀.lift.symm (((pd i₀).Q.norm b₀).symm (ψ₀ z))
  have hη₀_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω η₀ (ball (0 : ℂ) triv₀.R) :=
    (κ₀.lift.symm.contMDiff.comp ((pd i₀).Q.norm b₀).symm.contMDiff).comp_contMDiffOn hψ₀_hol
  have hη₀_ν : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) triv₀.R),
      r.val.domain.curve.ν (η₀ z) = domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz := by
    intro z hz
    apply κ₀.hom.injective
    apply ((pd i₀).Q.realise b₀).injective
    have h1 : κ₀.hom (r.val.domain.curve.ν (η₀ z)) =
        ((pd i₀).Q.obj b₀).val.curve.ν (κ₀.lift (η₀ z)) := κ₀.hom_ν (η₀ z)
    rw [h1]
    have h2 : κ₀.lift (η₀ z) = ((pd i₀).Q.norm b₀).symm (ψ₀ z) := κ₀.lift.apply_symm_apply _
    rw [h2, (pd i₀).Q.descent b₀, ((pd i₀).Q.norm b₀).apply_symm_apply]
    apply Subtype.ext
    rw [hψ₀_val z hz, domPt, κ₀.hom.apply_symm_apply, ((pd i₀).Q.realise b₀).apply_symm_apply]
  have hη₀_surj : ∀ z ∈ ball (0 : ℂ) triv₀.R, Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ z) := by
    intro z hz
    let e_iso := ((pd i₀).Q.norm b₀).symm.trans κ₀.lift.symm
    have he_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_iso (ψ₀ z) := by
      have hc := e_iso.contMDiff.contMDiffAt (x := ψ₀ z)
      have hcd := (contMDiffAt_iff.mp hc).2
      have hdr : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ₀ z) e_iso)
          (extChartAt 𝓘(ℝ, ℂ) (ψ₀ z) (ψ₀ z)) :=
        ((hcd.contDiffAt (by simp)).differentiableAt (by simp)).restrictScalars ℝ
      exact ⟨hc.continuousAt.continuousWithinAt, hdr.differentiableWithinAt⟩
    have he_inv_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_iso.symm (e_iso (ψ₀ z)) := by
      have hc := e_iso.symm.contMDiff.contMDiffAt (x := e_iso (ψ₀ z))
      have hcd := (contMDiffAt_iff.mp hc).2
      have hdr : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (e_iso (ψ₀ z)) e_iso.symm)
          (extChartAt 𝓘(ℝ, ℂ) (e_iso (ψ₀ z)) (e_iso (ψ₀ z))) :=
        ((hcd.contDiffAt (by simp)).differentiableAt (by simp)).restrictScalars ℝ
      exact ⟨hc.continuousAt.continuousWithinAt, hdr.differentiableWithinAt⟩
    have hψ_diff : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ₀ z := by
      have hc := hψ₀_hol.contMDiffAt (isOpen_ball.mem_nhds hz)
      have hcd := (contMDiffAt_iff.mp hc).2
      have hdr : DifferentiableAt ℝ (writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) z ψ₀)
          (extChartAt 𝓘(ℝ, ℂ) z z) :=
        ((hcd.contDiffAt (by simp)).differentiableAt (by simp)).restrictScalars ℝ
      exact ⟨hc.continuousAt.continuousWithinAt, hdr.differentiableWithinAt⟩
    have he_surj : Function.Surjective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_iso (ψ₀ z)) := by
      have hcomp := mfderiv_comp (e_iso (ψ₀ z)) (by simpa using he_diff) he_inv_diff
      have hid : (e_iso ∘ e_iso.symm) = id := funext fun x => e_iso.apply_symm_apply x
      rw [hid, mfderiv_id, e_iso.symm_apply_apply] at hcomp
      intro v
      exact ⟨mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e_iso.symm (e_iso (ψ₀ z)) v,
        congrArg (fun L : TangentSpace 𝓘(ℝ, ℂ) (e_iso (ψ₀ z)) →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (e_iso (ψ₀ z)) => L v)
          hcomp.symm⟩
    have hη_eq : η₀ = e_iso ∘ ψ₀ := rfl
    rw [hη_eq, mfderiv_comp z he_diff hψ_diff]
    exact he_surj.comp (hψ₀_surj z hz)
  let ψ_i : ℂ → ((pd i).Q.geom.norm b_i).surface.carrier :=
    fun z => (pd i).Q.norm b_i (κ_i.lift (η₀ z))
  have hψi_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω ψ_i (ball (0 : ℂ) R₁) :=
    (((pd i).Q.norm b_i).contMDiff.comp κ_i.lift.contMDiff).comp_contMDiffOn
      (hη₀_hol.mono (Metric.ball_subset_ball hR₁_le))
  let g' : ℂ → ℂ := fun z => triv_i.coord (((pd i).Q.geom.norm b_i).ν (ψ_i z)).val
  have hg'_eq : ∀ (z : ℂ) (hz : z ∈ ball (0 : ℂ) R₁),
      (if hz' : z ∈ ball (0 : ℂ) triv₀.R then
        triv_i.coord ((pd i).u (r.val.φ i (domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz'))) else 0) = g' z := by
    intro z hz
    have hz' : z ∈ ball (0 : ℂ) triv₀.R := Metric.ball_subset_ball hR₁_le hz
    rw [dif_pos hz']
    dsimp only [g', ψ_i]
    congr 1
    rw [← hη₀_ν z hz', hκ_i, κ_i.hom_ν]
    erw [(pd i).Q.descent b_i]
  have hν_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, TotalModel g (n + (α i).r)) ω
      (fun w => (((pd i).Q.geom.norm b_i).ν w).val) := (pd i).hQ b_i
  have hg'_hol : ContMDiffOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω g' (ball (0 : ℂ) R₁) :=
    triv_i.coord_hol.comp (hν_hol.comp_contMDiffOn hψi_hol) (fun z hz => by
      have hz' : z ∈ ball (0 : ℂ) triv₀.R := Metric.ball_subset_ball hR₁_le hz
      have hval : (((pd i).Q.geom.norm b_i).ν (ψ_i z)).val =
          (pd i).u (r.val.φ i (domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz')) := by
        dsimp only [ψ_i]
        rw [← hη₀_ν z hz', hκ_i, κ_i.hom_ν]
        erw [(pd i).Q.descent b_i]
      change (((pd i).Q.geom.norm b_i).ν (ψ_i z)).val ∈ triv_i.W_T
      rw [hval]
      exact hmaps_i z hz)
  have hg_diff : DifferentiableOn ℂ (fun z =>
      if hz : z ∈ ball (0 : ℂ) triv₀.R then
        triv_i.coord ((pd i).u (r.val.φ i (domPt pd i₀ triv₀ r b₀ hb₀ κ₀ z hz))) else 0)
      (ball (0 : ℂ) R₁) :=
    ((contMDiffOn_iff_contDiffOn.mp hg'_hol).differentiableOn (by simp)).congr hg'_eq
  exact ⟨hg_diff, ⟨η₀, hη₀_hol, hη₀_surj, hη₀_ν⟩⟩

end DomainEval

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare
end
