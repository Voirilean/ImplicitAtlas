import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PerturbedC1
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.TangentKer

/-!
# Transverse track with transversality

The tracking theorem of `TransverseTrack`, with one further output for every representative:
at the tracked point the normal derivative stays surjective.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical Real
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.SliceHomeoBwdStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.FibreChart
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Transverse
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.HolomorphicCompare
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.ThickenedChartPDE
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PerturbedC1
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
  (codimTwo_tangent_eq_ker sup_ker_eq_top_iff_surjective)

namespace ImplicitAtlas.Impl.Full.GW.ChartLaws.Track

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- A non-nodal point `z_a` maps to a smooth point of the curve patch `(pd i).Q`. -/
lemma smoothLocus_of_not_special
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {z_a : a.val.domain.curve.C} (hz_nspec : z_a ∉ specialPoints a.val.domain) :
    (pd i).u (a.val.φ i z_a) ∈
      (pd i).Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + (α i).r)) 𝓘(ℝ, TotalModel g (n + (α i).r)) := by
  let p_i : (pd i).Q.T := (pd i).u (a.val.φ i z_a)
  have hp_eq : p_i = ((pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a)).val := (pd i).hκ_a z_a
  have hp_proj : (pd i).Q.F.proj p_i = (pd i).b₀ := by
    rw [hp_eq]; exact ((pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a)).property
  by_contra hns
  obtain ⟨w₁, w₂, hne, hlifts⟩ := ((pd i).Q.geom.norm (pd i).b₀).two_lifts ⟨p_i, hp_proj⟩ hns
  have h1 : ((pd i).Q.geom.norm (pd i).b₀).ν w₁ = (pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a) :=
    Subtype.ext ((congrArg Subtype.val ((hlifts w₁).mpr (Or.inl rfl))).trans hp_eq)
  have h2 : ((pd i).Q.geom.norm (pd i).b₀).ν w₂ = (pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a) :=
    Subtype.ext ((congrArg Subtype.val ((hlifts w₂).mpr (Or.inr rfl))).trans hp_eq)
  have hQ : ∀ w, ((pd i).Q.geom.norm (pd i).b₀).ν w = (pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a) →
      a.val.domain.curve.ν ((pd i).κ_a.lift.symm (((pd i).Q.norm (pd i).b₀).symm w)) = z_a := by
    intro w hw
    apply (pd i).κ_a.hom.injective
    apply ((pd i).Q.realise (pd i).b₀).injective
    rw [← hw, (pd i).κ_a.hom_ν, Diffeomorph.apply_symm_apply]
    have hdesc := (pd i).Q.descent (pd i).b₀ (((pd i).Q.norm (pd i).b₀).symm w)
    simpa only [Diffeomorph.apply_symm_apply] using hdesc
  let n₁ := (pd i).κ_a.lift.symm (((pd i).Q.norm (pd i).b₀).symm w₁)
  let n₂ := (pd i).κ_a.lift.symm (((pd i).Q.norm (pd i).b₀).symm w₂)
  have hn_ne : n₁ ≠ n₂ := fun heq =>
    hne (((pd i).Q.norm (pd i).b₀).symm.injective ((pd i).κ_a.lift.symm.injective heq))
  exact hz_nspec (Or.inl ⟨n₁, n₂, hn_ne, hQ w₁ h1, hQ w₂ h2⟩)

/-- The derivative along the branch, without the transport of base points. -/
private lemma curveDerivative_eq (A : MarkedCurve g n) (u : A.curve.C → X) (z : A.curve.C)
    (t : branchTangent A z) :
    (curveDerivative A u z t : E) =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (u ∘ A.curve.ν) (branchAt A z) t : E) := by
  unfold curveDerivative
  generalize branchAt_spec A z = e
  revert t e
  unfold branchTangent
  generalize branchAt A z = b
  intro t e
  subst e
  rfl

private lemma mfderiv_chain_congr {N : Type} [TopologicalSpace N] [ChartedSpace ℂ N]
    (c : X → E) (f : N → X) {b b' : N} (h : b = b') {x : X} (hx : f b = x) (t : ℂ) :
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (f b) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f b t) : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c x (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) f b' t) := by
  subst h
  subst hx
  rfl

set_option maxHeartbeats 4000000 in
/-- Local continuous tracking of a single transverse intersection of `a.val.u` with `D` at `z_a`,
staying inside a prescribed open neighborhood `W_req` of `(pd i₀).u (a.val.φ i₀ z_a)`. -/
theorem exists_unique_transverse_track
    (hC1 : PerturbedC1Close)
    (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i₀ : ι)
    (D : IncidenceDivisor E X)
    (hT : TransverseToDivisor D a.val.domain a.val.u)
    (z_a : a.val.domain.curve.C) (hz_int : a.val.u z_a ∈ D.interior)
    (W_req : Set (pd i₀).Q.T) (hWreq_open : IsOpen W_req)
    (hz_Wreq : (pd i₀).u (a.val.φ i₀ z_a) ∈ W_req) :
    ∃ (W_p : Set (pd i₀).Q.T) (V_tr : Set (ThickenedMapSpace J β α))
      (track : ThickenedMapSpace J β α → (pd i₀).Q.T),
      IsOpen W_p ∧ (pd i₀).u (a.val.φ i₀ z_a) ∈ W_p ∧ W_p ⊆ W_req ∧
      @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V_tr ∧
      a.classOf ∈ V_tr ∧ V_tr ⊆ V_patch pd ∧
      @ContinuousOn _ _ (thickenedTopology (J := J) (β := β) (α := α) gm) _ track V_tr ∧
      track a.classOf = (pd i₀).u (a.val.φ i₀ z_a) ∧
      ∀ y ∈ V_tr, ∀ r : StableThickened J β α, r.classOf = y →
        ∃ z : r.val.domain.curve.C,
          (pd i₀).u (r.val.φ i₀ z) ∈ W_p ∧
          (pd i₀).u (r.val.φ i₀ z) = track y ∧
          r.val.u z ∈ D.interior ∧
          (∀ z' : r.val.domain.curve.C,
            (pd i₀).u (r.val.φ i₀ z') ∈ W_p → r.val.u z' ∈ D.carrier → z' = z) ∧
          (z ∉ specialPoints r.val.domain →
            Function.Surjective (normalDerivative D r.val.domain r.val.u z)) := by
  letI := J.ac.manifold
  letI : FiniteDimensional ℝ E := J.ac.finite
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  -- 1. Adapted codimension-2 chart around a.val.u z_a ∈ D.interior
  have hx_car : a.val.u z_a ∈ D.carrier := hz_int.1
  have hx_nbdry : a.val.u z_a ∉ D.bdry := hz_int.2
  have hz_nspec : z_a ∉ specialPoints a.val.domain := (hT.2.2 z_a hx_car).1
  have hnd_surj : Function.Surjective (normalDerivative D a.val.domain a.val.u z_a) :=
    (hT.2.2 z_a hx_car).2
  obtain ⟨c, hc_atlas, hx_src, p, hp_surj, hnorm_surj, htang_eq, hchar⟩ :=
    D.localModel (a.val.u z_a) hx_car
  have hleft : ∀ x ∈ c.source, (x ∈ D.carrier ↔ p (c x) = 0) ∧ x ∉ D.bdry := by
    rcases hchar with ⟨_, hl⟩ | ⟨hb, _⟩
    · exact hl
    · exact (hx_nbdry hb).elim
  -- 2. Fixed local fibre trivializations trivs around (pd i).u (a.val.φ i z_a)
  let p_i : ∀ i : ι, (pd i).Q.T := fun i => (pd i).u (a.val.φ i z_a)
  have hp_proj : ∀ i : ι, (pd i).Q.F.proj (p_i i) = (pd i).b₀ := fun i => by
    change (pd i).Q.F.proj ((pd i).u (a.val.φ i z_a)) = (pd i).b₀
    rw [(pd i).hκ_a z_a]
    exact ((pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z_a)).property
  have htriv_ex : ∀ i : ι, Nonempty (LocalFibreTriv (pd i).Q (pd i).b₀ (p_i i)) := fun i =>
    exists_localFibreTriv (pd i).Q (pd i).b₀ (p_i i) (hp_proj i)
      (smoothLocus_of_not_special pd i hz_nspec)
  let trivs : ∀ i : ι, LocalFibreTriv (pd i).Q (pd i).b₀ (p_i i) := fun i => (htriv_ex i).some
  -- 3. Center base points and domPt at 0 = z_a
  have hba_eq : ∀ i : ι, baseMap pd i a.classOf = (pd i).b₀ := fun i => baseMap_center pd i
  have hba_U : ∀ i : ι, baseMap pd i a.classOf ∈ (trivs i).U_B := fun i => by
    rw [hba_eq i]; exact (trivs i).b₀_mem
  have hba_tgt : ∀ i : ι, baseMap pd i a.classOf ∈ (pd i).f.target := fun i => by
    rw [hba_eq i, ← (pd i).hf_m₀]; exact (pd i).f.map_source (pd i).hm₀
  have hba_cb : ∀ i : ι, baseMap pd i a.classOf ∈
      (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source := fun i => by
    rw [hba_eq i]; exact mem_chart_source _ _
  let κ_a_i : ∀ i : ι, MarkedCurve.Iso a.val.domain
      (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (baseMap pd i a.classOf)).val) :=
    fun i => (hba_eq i).symm ▸ (pd i).κ_a
  have hκ_a_i : ∀ i x, (pd i).u (a.val.φ i x) =
      ((pd i).Q.realise (baseMap pd i a.classOf) ((κ_a_i i).hom x)).val := by
    intro i x
    have haux : ∀ (b_i : (pd i).Q.B) (h : (pd i).b₀ = b_i),
        (pd i).u (a.val.φ i x) =
          ((pd i).Q.realise b_i ((h ▸ (pd i).κ_a).hom x)).val := by
      rintro _ rfl; exact (pd i).hκ_a x
    exact haux (baseMap pd i a.classOf) (hba_eq i).symm
  have hdom0 : domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf) (hba_U i₀) (κ_a_i i₀)
      0 (mem_ball_self (trivs i₀).R_pos) = z_a := by
    apply φ_injective a i₀
    have hu_eq : (pd i₀).u (a.val.φ i₀ (domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf)
        (hba_U i₀) (κ_a_i i₀) 0 (mem_ball_self (trivs i₀).R_pos))) = (pd i₀).u (a.val.φ i₀ z_a) := by
      rw [u_φ_domPt pd i₀ (trivs i₀) (hba_U i₀) (κ_a_i i₀) (hκ_a_i i₀) 0 (mem_ball_self (trivs i₀).R_pos),
        hba_eq i₀, (trivs i₀).Φ_center]
    exact (pd i₀).u.injOn ((pd i₀).ha_mem _) ((pd i₀).ha_mem z_a) hu_eq
  -- 4. Choose R_eval < (trivs i₀).R so a maps closedBall 0 R_eval into c.source and (trivs i).W_T
  have hκa_symm_cont : Continuous (κ_a_i i₀).hom.symm := by
    rw [((pd i₀).Q.obj (baseMap pd i₀ a.classOf)).val.curve.isQuotientMap.continuous_iff]
    have hcomp : (κ_a_i i₀).hom.symm ∘ ((pd i₀).Q.obj (baseMap pd i₀ a.classOf)).val.curve.ν =
        a.val.domain.curve.ν ∘ (κ_a_i i₀).lift.symm := by
      funext w
      apply (κ_a_i i₀).hom.injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [(κ_a_i i₀).hom_ν, (κ_a_i i₀).lift.apply_symm_apply]
      rfl
    change Continuous ((κ_a_i i₀).hom.symm ∘ ((pd i₀).Q.obj (baseMap pd i₀ a.classOf)).val.curve.ν)
    rw [hcomp]
    exact a.val.domain.curve.isQuotientMap.continuous.comp (κ_a_i i₀).lift.symm.contMDiff.continuous
  let dom_a : ℂ → a.val.domain.curve.C := fun z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf) (hba_U i₀) (κ_a_i i₀) z hz
    else z_a
  have hdom_a_cont : ContinuousOn dom_a (ball (0 : ℂ) (trivs i₀).R) := by
    rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous (fun z : ball (0 : ℂ) (trivs i₀).R =>
        (⟨(trivs i₀).Φ (baseMap pd i₀ a.classOf, z.1),
          (trivs i₀).Φ_proj _ (hba_U i₀) z.1 z.2⟩ : (pd i₀).Q.F.fibre (baseMap pd i₀ a.classOf))) :=
      Continuous.subtype_mk
        ((continuousOn_iff_continuous_restrict.mp
          ((trivs i₀).Φ_cont.comp (continuousOn_const.prod continuousOn_id)
            (fun z hz => ⟨hba_U i₀, hz⟩)))) _
    exact (hκa_symm_cont.comp (((pd i₀).Q.realise _).symm.continuous.comp h1)).congr
      fun z => by dsimp only [Set.restrict, dom_a, domPt, Function.comp_apply]; rw [dif_pos z.2]
  have hgood_open : IsOpen {z ∈ ball (0 : ℂ) (trivs i₀).R |
      a.val.u (dom_a z) ∈ c.source ∧ ∀ i : ι, (pd i).u (a.val.φ i (dom_a z)) ∈ (trivs i).W_T} := by
    have hu_cont : ContinuousOn (fun z => a.val.u (dom_a z)) (ball (0 : ℂ) (trivs i₀).R) :=
      (a.val.domain.curve.isQuotientMap.continuous_iff.mpr a.val.smooth.continuous).comp_continuousOn
        hdom_a_cont
    have hc_open : IsOpen (ball (0 : ℂ) (trivs i₀).R ∩ (fun z => a.val.u (dom_a z)) ⁻¹' c.source) :=
      hu_cont.isOpen_inter_preimage isOpen_ball c.open_source
    have hi_open : ∀ i : ι, IsOpen (ball (0 : ℂ) (trivs i₀).R ∩
        (fun z => (pd i).u (a.val.φ i (dom_a z))) ⁻¹' (trivs i).W_T) := fun i => by
      have hφ_cont : ContinuousOn (fun z => (pd i).u (a.val.φ i (dom_a z))) (ball (0 : ℂ) (trivs i₀).R) :=
        (pd i).u.continuousOn.comp
          ((a.val.domain.curve.isQuotientMap.continuous_iff.mpr
            (a.val.identifies i).contMDiff_comp.continuous).comp_continuousOn hdom_a_cont)
          (fun z _ => (pd i).ha_mem _)
      exact hφ_cont.isOpen_inter_preimage isOpen_ball (trivs i).W_T_open
    have heq : {z ∈ ball (0 : ℂ) (trivs i₀).R |
        a.val.u (dom_a z) ∈ c.source ∧ ∀ i : ι, (pd i).u (a.val.φ i (dom_a z)) ∈ (trivs i).W_T} =
        (ball (0 : ℂ) (trivs i₀).R ∩ (fun z => a.val.u (dom_a z)) ⁻¹' c.source) ∩
        ⋂ i : ι, (ball (0 : ℂ) (trivs i₀).R ∩
          (fun z => (pd i).u (a.val.φ i (dom_a z))) ⁻¹' (trivs i).W_T) := by
      ext z
      simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_iInter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, fun i => ⟨h1, h3 i⟩⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, fun i => (h3 i).2⟩⟩
    rw [heq]
    exact hc_open.inter (isOpen_iInter_of_finite hi_open)
  have h0_good : (0 : ℂ) ∈ {z ∈ ball (0 : ℂ) (trivs i₀).R |
      a.val.u (dom_a z) ∈ c.source ∧ ∀ i : ι, (pd i).u (a.val.φ i (dom_a z)) ∈ (trivs i).W_T} := by
    refine ⟨mem_ball_self (trivs i₀).R_pos, ?_, fun i => ?_⟩
    · dsimp only [dom_a]; rw [dif_pos (mem_ball_self (trivs i₀).R_pos), hdom0]; exact hx_src
    · dsimp only [dom_a]; rw [dif_pos (mem_ball_self (trivs i₀).R_pos), hdom0]; exact (trivs i).p_mem
  obtain ⟨R_good, hRgood_pos, hRgood_sub⟩ := Metric.isOpen_iff.mp hgood_open 0 h0_good
  let R_eval : ℝ := min (R_good / 2) ((trivs i₀).R / 2)
  have hReval_pos : 0 < R_eval := lt_min (half_pos hRgood_pos) (half_pos (trivs i₀).R_pos)
  have hReval_lt : R_eval < (trivs i₀).R :=
    lt_of_le_of_lt (min_le_right _ _) (half_lt_self (trivs i₀).R_pos)
  have hReval_lt_good : R_eval < R_good :=
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hRgood_pos)
  let R₁ : ℝ := 3 * R_eval / 4
  let R₂ : ℝ := R_eval / 2
  have hR₂_pos : 0 < R₂ := half_pos hReval_pos
  have hR₂_lt : R₂ < R₁ := by dsimp only [R₁, R₂]; linarith
  have hR₁_lt : R₁ < R_eval := by dsimp only [R₁]; linarith
  have hmaps_a_c : ∀ (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      a.val.u (domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf) (hba_U i₀) (κ_a_i i₀) z
        (closedBall_subset_ball hReval_lt hz)) ∈ c.source := fun z hz => by
    have hmem := (hRgood_sub (closedBall_subset_ball hReval_lt_good hz)).2.1
    dsimp only [dom_a] at hmem
    rwa [dif_pos (closedBall_subset_ball hReval_lt hz)] at hmem
  have hmaps_a_i : ∀ (i : ι) (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) R_eval),
      (pd i).u (a.val.φ i (domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf) (hba_U i₀) (κ_a_i i₀) z
        (closedBall_subset_ball hReval_lt hz))) ∈ (trivs i).W_T := fun i z hz => by
    have hmem := (hRgood_sub (closedBall_subset_ball hReval_lt_good hz)).2.2 i
    dsimp only [dom_a] at hmem
    rwa [dif_pos (closedBall_subset_ball hReval_lt hz)] at hmem
  -- 5. Transversality of v_a at 0
  let v_a : ℂ → E := fun z =>
    if hz : z ∈ ball (0 : ℂ) (trivs i₀).R then
      c (a.val.u (domPt pd i₀ (trivs i₀) a (baseMap pd i₀ a.classOf) (hba_U i₀) (κ_a_i i₀) z hz))
    else 0
  have hpde_a := thickened_chart_pde pd i₀ trivs c hc_atlas a (fun i => baseMap pd i a.classOf)
    hba_U hba_tgt hba_cb κ_a_i hκ_a_i (fun i x => (pd i).ha_mem x) (lt_trans hR₁_lt hReval_lt).le
    (fun z hz => hmaps_a_c z (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hz)))
    (fun i z hz => hmaps_a_i i z (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hz)))
  have hv_a_sm : ContDiffOn ℝ ∞ v_a (ball 0 R₁) := hpde_a.1
  have hv_a_0 : p (v_a 0) = 0 := by
    dsimp only [v_a]
    rw [dif_pos (mem_ball_self (trivs i₀).R_pos), hdom0]
    exact (hleft (a.val.u z_a) hx_src).1.mp hx_car
  have hv_a_surj : Function.Surjective (p.comp (fderiv ℝ v_a 0)) := by
    obtain ⟨η_a, hη_ν, hη_fd⟩ := hpde_a.2.2.2
    obtain ⟨hfd0, hη_surj⟩ := hη_fd 0 (mem_ball_self (lt_trans hR₂_pos hR₂_lt))
    have hη0_eq : a.val.domain.curve.ν (η_a 0) = z_a :=
      (hη_ν 0 (mem_ball_self (trivs i₀).R_pos)).trans hdom0
    have hbr_eq : branchAt a.val.domain z_a = η_a 0 :=
      branchAt_unique a.val.domain z_a hz_nspec (η_a 0) hη0_eq
    have hsup : LinearMap.range (curveDerivative a.val.domain a.val.u z_a) ⊔ D.tangent (a.val.u z_a) = ⊤ :=
      (normalDerivative_surjective_iff D a.val.domain a.val.u z_a).mp hnd_surj
    have hcd_eq : ∀ (b : a.val.domain.curve.N) (hb : a.val.domain.curve.ν b = z_a),
        branchAt a.val.domain z_a = b →
        ∀ t : branchTangent a.val.domain z_a,
          ∃ v : TangentSpace 𝓘(ℝ, ℂ) b,
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u (a.val.domain.curve.ν b)))
              ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.val.u ∘ a.val.domain.curve.ν) b) v) =
            (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u z_a)) (curveDerivative a.val.domain a.val.u z_a t) := by
      intro b hb hbr
      subst hbr
      intro t
      refine ⟨t, ?_⟩
      unfold curveDerivative
      generalize hspec : a.val.domain.curve.ν (branchAt a.val.domain z_a) = z' at hb ⊢
      subst hb
      rfl
    intro w
    obtain ⟨v_E, hv_E⟩ := hnorm_surj w
    obtain ⟨v₁, ⟨t, rfl⟩, v₂, hv₂_tang, hvE_eq⟩ :=
      Submodule.mem_sup.mp (show v_E ∈ LinearMap.range (curveDerivative a.val.domain a.val.u z_a) ⊔
        D.tangent (a.val.u z_a) from hsup.symm ▸ Submodule.mem_top)
    have hv₂_ker : p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u z_a) v₂) = 0 := by
      rw [htang_eq] at hv₂_tang
      exact hv₂_tang
    obtain ⟨v_N, hv_N⟩ := hcd_eq (η_a 0) hη0_eq hbr_eq t
    obtain ⟨ζ, hζ⟩ := hη_surj v_N
    refine ⟨ζ, ?_⟩
    change p (fderiv ℝ v_a 0 ζ) = w
    rw [hfd0]
    change p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u (a.val.domain.curve.ν (η_a 0)))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (a.val.u ∘ a.val.domain.curve.ν) (η_a 0)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η_a 0 ζ))) = w
    rw [hζ, hv_N]
    have hsum : p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (a.val.u z_a)
        (curveDerivative a.val.domain a.val.u z_a t + v₂)) = w := by
      rw [hvE_eq]; exact hv_E
    rw [map_add, map_add, hv₂_ker, add_zero] at hsum
    exact hsum
  -- 6. Apply exists_unique_transverse_zero to v_a on ball 0 R₂
  obtain ⟨r₀, η_tr, C_tr, hr₀_pos, hr₀_lt_R₂, hηtr_pos, hCtr_pos, htr_a⟩ :=
    exists_unique_transverse_zero p v_a hR₂_pos
      ((hv_a_sm.mono (Metric.ball_subset_ball hR₂_lt.le)).of_le (by simp)) hv_a_0 hv_a_surj
  -- 7. Choose U_Bp ⊆ (trivs i₀).U_B and r_p ≤ r₀ so Φ(U_Bp × ball 0 r_p) ⊆ W_req
  have hΦ_req_open : IsOpen (((trivs i₀).U_B ×ˢ ball (0 : ℂ) (trivs i₀).R) ∩ (trivs i₀).Φ ⁻¹' W_req) :=
    (trivs i₀).Φ_cont.isOpen_inter_preimage ((trivs i₀).U_B_open.prod isOpen_ball) hWreq_open
  obtain ⟨U_Bp, B_req, hUBp_open, hBreq_open, hb₀_UBp, h0_Breq, hUBp_sub⟩ :=
    isOpen_prod_iff.mp hΦ_req_open (pd i₀).b₀ 0
      ⟨⟨(trivs i₀).b₀_mem, mem_ball_self (trivs i₀).R_pos⟩, by
        change (trivs i₀).Φ ((pd i₀).b₀, 0) ∈ W_req; rw [(trivs i₀).Φ_center]; exact hz_Wreq⟩
  obtain ⟨r_req, hrreq_pos, hrreq_sub⟩ := Metric.isOpen_iff.mp hBreq_open 0 h0_Breq
  let r_p : ℝ := min r₀ r_req
  have hrp_pos : 0 < r_p := lt_min hr₀_pos hrreq_pos
  have hrp_le_r₀ : r_p ≤ r₀ := min_le_left _ _
  have hrp_le_req : r_p ≤ r_req := min_le_right _ _
  let W_p : Set (pd i₀).Q.T :=
    {q ∈ (trivs i₀).W_T | (pd i₀).Q.F.proj q ∈ U_Bp ∧ (trivs i₀).coord q ∈ ball (0 : ℂ) r_p}
  have hWp_open : IsOpen W_p := by
    have h1 : IsOpen ((trivs i₀).W_T ∩ (pd i₀).Q.F.proj ⁻¹' U_Bp) :=
      (trivs i₀).W_T_open.inter (hUBp_open.preimage (pd i₀).Q.geom.projection.continuous)
    have h2 : IsOpen ((trivs i₀).W_T ∩ (trivs i₀).coord ⁻¹' ball (0 : ℂ) r_p) :=
      (trivs i₀).coord_cont.isOpen_inter_preimage (trivs i₀).W_T_open isOpen_ball
    have heq : W_p = ((trivs i₀).W_T ∩ (pd i₀).Q.F.proj ⁻¹' U_Bp) ∩
        ((trivs i₀).W_T ∩ (trivs i₀).coord ⁻¹' ball (0 : ℂ) r_p) := by
      ext q; simp only [W_p, mem_setOf_eq, mem_inter_iff, mem_preimage]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩, fun ⟨⟨h1, h2⟩, ⟨_, h3⟩⟩ => ⟨h1, h2, h3⟩⟩
    rw [heq]; exact h1.inter h2
  have hp_mem_Wp : p_i i₀ ∈ W_p := by
    refine ⟨(trivs i₀).p_mem, by rw [hp_proj i₀]; exact hb₀_UBp, ?_⟩
    have hcoord0 : (trivs i₀).coord (p_i i₀) = 0 := by
      have h1 := (trivs i₀).coord_Φ (pd i₀).b₀ (trivs i₀).b₀_mem 0 (mem_ball_self (trivs i₀).R_pos)
      rwa [(trivs i₀).Φ_center] at h1
    rw [hcoord0]; exact mem_ball_self hrp_pos
  have hWp_sub_req : W_p ⊆ W_req := fun q hq => by
    have hΦq : (trivs i₀).Φ ((pd i₀).Q.F.proj q, (trivs i₀).coord q) = q := (trivs i₀).Φ_coord q hq.1
    rw [← hΦq]
    have hpair : ((pd i₀).Q.F.proj q, (trivs i₀).coord q) ∈ U_Bp ×ˢ B_req :=
      ⟨hq.2.1, hrreq_sub (Metric.ball_subset_ball hrp_le_req hq.2.2)⟩
    exact (hUBp_sub hpair).2
  -- 8. Apply perturbed_c1_close_at_rep at a with tolerance η_eff
  let Pnorm : ℝ := ‖p‖ + 1
  have hPnorm_pos : 0 < Pnorm := by positivity
  let η_eff : ℝ := min η_tr (r_p / (2 * C_tr * Pnorm))
  have hηeff_pos : 0 < η_eff := lt_min hηtr_pos (by positivity)
  have hηeff_le_tr : η_eff ≤ η_tr := min_le_left _ _
  have hηeff_le_rp : η_eff ≤ r_p / (2 * C_tr * Pnorm) := min_le_right _ _
  obtain ⟨V_a, hVa_open, ha_Va, hVa_sub, hVa_bases, hVa_close⟩ :=
    perturbed_c1_close_at_rep hC1 gm pd i₀ trivs c hc_atlas a (a_mem_V_patch pd)
      hba_U hba_tgt hba_cb κ_a_i hκ_a_i hR₂_pos hR₂_lt hR₁_lt hReval_lt
      hmaps_a_c hmaps_a_i hηeff_pos
  let V_tr : Set (ThickenedMapSpace J β α) := V_a ∩ (V_patch pd ∩ baseMap pd i₀ ⁻¹' U_Bp)
  have hVtr_open : IsOpen V_tr :=
    hVa_open.inter ((continuousOn_baseMap gm pd i₀).isOpen_inter_preimage (isOpen_V_patch gm pd) hUBp_open)
  have ha_Vtr : a.classOf ∈ V_tr := ⟨ha_Va, a_mem_V_patch pd, by
    show baseMap pd i₀ a.classOf ∈ U_Bp; rw [hba_eq i₀]; exact hb₀_UBp⟩
  have hVtr_sub : V_tr ⊆ V_patch pd := fun y hy => hy.2.1
  -- 9. For each y ∈ V_tr, construct the unique zero ζ(y) in ball 0 (r_p / 2) and track(y)
  have hex_rep : ∀ (y : ThickenedMapSpace J β α) (hy : y ∈ V_tr)
      (r : StableThickened J β α) (hr : r.classOf = y),
      ∃ ζ : ℂ, ‖ζ‖ < r_p / 2 ∧
        ∃ z : r.val.domain.curve.C,
          (pd i₀).u (r.val.φ i₀ z) = (trivs i₀).Φ (baseMap pd i₀ y, ζ) ∧
          (pd i₀).u (r.val.φ i₀ z) ∈ W_p ∧
          r.val.u z ∈ D.interior ∧
          (∀ z' : r.val.domain.curve.C,
            (pd i₀).u (r.val.φ i₀ z') ∈ W_p → r.val.u z' ∈ D.carrier → z' = z) ∧
          (z ∉ specialPoints r.val.domain →
            Function.Surjective (normalDerivative D r.val.domain r.val.u z)) ∧
          ∀ (hb₁ : baseMap pd i₀ r.classOf ∈ (trivs i₀).U_B)
            (κ₁ : MarkedCurve.Iso r.val.domain
              (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r.classOf)).val)),
            (∀ x, (pd i₀).u (r.val.φ i₀ x) =
              ((pd i₀).Q.realise (baseMap pd i₀ r.classOf) (κ₁.hom x)).val) →
            let v_r : ℂ → E := fun w =>
              if hw : w ∈ ball (0 : ℂ) (trivs i₀).R then
                c (r.val.u (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁ κ₁ w hw))
              else 0
            p (v_r ζ) = 0 ∧ Function.Surjective (p.comp (fderiv ℝ v_r ζ)) ∧
            ∀ w ∈ closedBall (0 : ℂ) r₀, p (v_r w) = 0 → w = ζ := by
    intro y hy r hr
    subst hr
    have hr_Va : r.classOf ∈ V_a := hy.1
    have hb_all := hVa_bases r.classOf hr_Va
    have hb₁_U : baseMap pd i₀ r.classOf ∈ (trivs i₀).U_B := (hb_all i₀).1
    have hex_κ : ∀ i : ι, ∃ κ : MarkedCurve.Iso r.val.domain
        (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (baseMap pd i r.classOf)).val),
        ∀ x, (pd i).u (r.val.φ i x) = ((pd i).Q.realise (baseMap pd i r.classOf) (κ.hom x)).val :=
      fun i => exists_fibre_iso pd i (hVtr_sub hy) r rfl
    choose κ_all hκ_all using hex_κ
    let κ₁ := κ_all i₀
    have hκ₁ := hκ_all i₀
    obtain ⟨hmaps_r_c, hmaps_r_i, hv_r_sm, hv_r_close⟩ := hVa_close r hr_Va hb₁_U κ₁ hκ₁
    let v_r : ℂ → E := fun w =>
      if hw : w ∈ ball (0 : ℂ) (trivs i₀).R then
        c (r.val.u (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁_U κ₁ w hw))
      else 0
    obtain ⟨ζ, hζ_cl, hζ_zero, hζ_norm, hζ_surj, hζ_uniq⟩ :=
      htr_a v_r ((hv_r_sm.mono (Metric.ball_subset_ball hR₂_lt.le)).of_le (by simp))
        (fun w hw => lt_of_lt_of_le (hv_r_close w hw).1 hηeff_le_tr)
        (fun w hw => lt_of_lt_of_le (hv_r_close w hw).2 hηeff_le_tr)
    have hζ_lt_half : ‖ζ‖ < r_p / 2 := by
      have hpv0 : p (v_r 0) = p (v_r 0 - v_a 0) := by rw [map_sub, hv_a_0, sub_zero]
      have h0_lt : ‖v_r 0 - v_a 0‖ < η_eff := (hv_r_close 0 (mem_ball_self hR₂_pos)).1
      calc ‖ζ‖ ≤ C_tr * ‖p (v_r 0)‖ := hζ_norm
        _ = C_tr * ‖p (v_r 0 - v_a 0)‖ := by rw [hpv0]
        _ ≤ C_tr * (‖p‖ * ‖v_r 0 - v_a 0‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hCtr_pos)
        _ < C_tr * (Pnorm * η_eff) := by
            refine mul_lt_mul_of_pos_left ?_ hCtr_pos
            calc ‖p‖ * ‖v_r 0 - v_a 0‖ ≤ Pnorm * ‖v_r 0 - v_a 0‖ :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
              _ < Pnorm * η_eff := mul_lt_mul_of_pos_left h0_lt hPnorm_pos
        _ ≤ C_tr * (Pnorm * (r_p / (2 * C_tr * Pnorm))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCtr_pos)
            exact mul_le_mul_of_nonneg_left hηeff_le_rp (le_of_lt hPnorm_pos)
        _ = r_p / 2 := by field_simp; ring
    have hζ_rp : ζ ∈ ball (0 : ℂ) r_p := by
      rw [mem_ball_zero_iff]; linarith
    have hζ_ev : ζ ∈ closedBall (0 : ℂ) R_eval :=
      Metric.closedBall_subset_closedBall (le_trans hr₀_lt_R₂.le (lt_trans hR₂_lt hR₁_lt).le) hζ_cl
    have hζ_R : ζ ∈ ball (0 : ℂ) (trivs i₀).R := closedBall_subset_ball hReval_lt hζ_ev
    let z := domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁_U κ₁ ζ hζ_R
    have hz_uφ : (pd i₀).u (r.val.φ i₀ z) = (trivs i₀).Φ (baseMap pd i₀ r.classOf, ζ) :=
      u_φ_domPt pd i₀ (trivs i₀) hb₁_U κ₁ hκ₁ ζ hζ_R
    have hz_Wp : (pd i₀).u (r.val.φ i₀ z) ∈ W_p := by
      rw [hz_uφ]
      refine ⟨(trivs i₀).Φ_mem _ hb₁_U ζ hζ_R, ?_, ?_⟩
      · rw [(trivs i₀).Φ_proj _ hb₁_U ζ hζ_R]; exact hy.2.2
      · rw [(trivs i₀).coord_Φ _ hb₁_U ζ hζ_R]; exact hζ_rp
    have hz_src : r.val.u z ∈ c.source := hmaps_r_c ζ hζ_ev
    have hz_int' : r.val.u z ∈ D.interior := by
      have hzero' : p (c (r.val.u z)) = 0 := by
        dsimp only [v_r] at hζ_zero; rwa [dif_pos hζ_R] at hζ_zero
      exact ⟨(hleft _ hz_src).1.mpr hzero', (hleft _ hz_src).2⟩
    have hz_uniq : ∀ z' : r.val.domain.curve.C,
        (pd i₀).u (r.val.φ i₀ z') ∈ W_p → r.val.u z' ∈ D.carrier → z' = z := by
      intro z' hz'_Wp hz'_car
      let w' : ℂ := (trivs i₀).coord ((pd i₀).u (r.val.φ i₀ z'))
      have hw'_rp : w' ∈ ball (0 : ℂ) r_p := hz'_Wp.2.2
      have hw'_cl : w' ∈ closedBall (0 : ℂ) r₀ :=
        (ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall hrp_le_r₀)) hw'_rp
      have hw'_ev : w' ∈ closedBall (0 : ℂ) R_eval :=
        Metric.closedBall_subset_closedBall (le_trans hr₀_lt_R₂.le (lt_trans hR₂_lt hR₁_lt).le) hw'_cl
      have hw'_R : w' ∈ ball (0 : ℂ) (trivs i₀).R := closedBall_subset_ball hReval_lt hw'_ev
      have hproj_z' : (pd i₀).Q.F.proj ((pd i₀).u (r.val.φ i₀ z')) = baseMap pd i₀ r.classOf :=
        baseMap_eq_of_rep pd i₀ (hVtr_sub hy) r rfl z'
      have hz'_dom : z' = domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁_U κ₁ w' hw'_R := by
        apply φ_injective r i₀
        have hu_eq : (pd i₀).u (r.val.φ i₀ z') =
            (pd i₀).u (r.val.φ i₀ (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁_U κ₁ w' hw'_R)) := by
          rw [u_φ_domPt pd i₀ (trivs i₀) hb₁_U κ₁ hκ₁ w' hw'_R, ← hproj_z']
          exact ((trivs i₀).Φ_coord _ hz'_Wp.1).symm
        have h1 : r.val.φ i₀ z' ∈ (pd i₀).u.source := (hVtr_sub hy) _ ⟨z', rfl⟩ i₀
        have h2 : r.val.φ i₀ (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁_U κ₁ w' hw'_R) ∈
            (pd i₀).u.source := (hVtr_sub hy) _ ⟨_, rfl⟩ i₀
        exact (pd i₀).u.injOn h1 h2 hu_eq
      have hw'_zero : p (v_r w') = 0 := by
        dsimp only [v_r]; rw [dif_pos hw'_R, ← hz'_dom]
        exact (hleft _ (hz'_dom ▸ hmaps_r_c w' hw'_ev)).1.mp hz'_car
      have hw'_eq : w' = ζ := hζ_uniq w' hw'_cl hw'_zero
      rw [hz'_dom]
      congr 1
    -- For any other choice κ₁' of fibre iso, domPt is identical hence v_r' = v_r
    have hv_eq_any : ∀ (hb₁' : baseMap pd i₀ r.classOf ∈ (trivs i₀).U_B)
        (κ₁' : MarkedCurve.Iso r.val.domain
          (dropAux (n := n) (r := (α i₀).r) ((pd i₀).Q.obj (baseMap pd i₀ r.classOf)).val)),
        (∀ x, (pd i₀).u (r.val.φ i₀ x) =
          ((pd i₀).Q.realise (baseMap pd i₀ r.classOf) (κ₁'.hom x)).val) →
        (fun w => if hw : w ∈ ball (0 : ℂ) (trivs i₀).R then
          c (r.val.u (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb₁' κ₁' w hw)) else 0) = v_r := by
      intro hb₁' κ₁' hκ₁'
      funext w
      by_cases hw : w ∈ ball (0 : ℂ) (trivs i₀).R
      · rw [dif_pos hw]; dsimp only [v_r]; rw [dif_pos hw]
        congr 2
        apply φ_injective r i₀
        have hu1 := u_φ_domPt pd i₀ (trivs i₀) hb₁' κ₁' hκ₁' w hw
        have hu2 := u_φ_domPt pd i₀ (trivs i₀) hb₁_U κ₁ hκ₁ w hw
        exact (pd i₀).u.injOn ((hVtr_sub hy) _ ⟨_, rfl⟩ i₀) ((hVtr_sub hy) _ ⟨_, rfl⟩ i₀) (hu1.trans hu2.symm)
      · rw [dif_neg hw]; dsimp only [v_r]; rw [dif_neg hw]
    have hz_surj : z ∉ specialPoints r.val.domain →
        Function.Surjective (normalDerivative D r.val.domain r.val.u z) := by
      intro hz_ns
      have hR₁_le : R₁ ≤ (trivs i₀).R := (lt_trans hR₁_lt hReval_lt).le
      obtain ⟨_, _, _, η₀, hη₀ν, hη₀d⟩ := thickened_chart_pde pd i₀ trivs c hc_atlas r
        (fun i => baseMap pd i r.classOf) (fun i => (hb_all i).1) (fun i => (hb_all i).2.1)
        (fun i => (hb_all i).2.2) κ_all hκ_all (fun i x => (hVtr_sub hy) _ ⟨x, rfl⟩ i)
        hR₁_le
        (fun w hw => hmaps_r_c w (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hw)))
        (fun i w hw => hmaps_r_i i w (ball_subset_closedBall (Metric.ball_subset_ball hR₁_lt.le hw)))
      have hζ_R₁ : ζ ∈ ball (0 : ℂ) R₁ := by
        rw [mem_ball_zero_iff]
        exact lt_of_le_of_lt (mem_closedBall_zero_iff.mp hζ_cl) (lt_trans hr₀_lt_R₂ hR₂_lt)
      have hd : fderiv ℝ v_r ζ = _ := (hη₀d ζ hζ_R₁).1
      have hν : r.val.domain.curve.ν (η₀ ζ) = z := hη₀ν ζ hζ_R
      have hbr : branchAt r.val.domain z = η₀ ζ := branchAt_unique r.val.domain z hz_ns _ hν
      have htan := codimTwo_tangent_eq_ker D.toCodimTwoSubmanifold hc_atlas hp_surj hleft hz_src
        hz_int'.1
      have hcomp : Function.Surjective
          ((p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u z))).toLinearMap.comp
            (curveDerivative r.val.domain r.val.u z)) := by
        intro q
        obtain ⟨w, hw⟩ := hζ_surj q
        refine ⟨(mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ ζ w : ℂ), ?_⟩
        change p (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u z)
          (curveDerivative r.val.domain r.val.u z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ ζ w : ℂ))) = q
        rw [curveDerivative_eq]
        have h := mfderiv_chain_congr c (r.val.u ∘ r.val.domain.curve.ν) hbr.symm
          (x := r.val.u z) (by rw [Function.comp_apply, hν])
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) η₀ ζ w : ℂ)
        rw [← h, ← hw]
        change _ = p (fderiv ℝ v_r ζ w)
        rw [hd]
        rfl
      have hL : Function.Surjective
          (p.comp (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) c (r.val.u z))).toLinearMap := by
        intro q
        obtain ⟨t, ht⟩ := hcomp q
        exact ⟨_, ht⟩
      rw [normalDerivative_surjective_iff]
      rw [htan]
      exact (sup_ker_eq_top_iff_surjective hL).mpr hcomp
    refine ⟨ζ, hζ_lt_half, z, hz_uφ, hz_Wp, hz_int', hz_uniq, hz_surj, fun hb₁' κ₁' hκ₁' => ?_⟩
    rw [hv_eq_any hb₁' κ₁' hκ₁']
    exact ⟨hζ_zero, hζ_surj, hζ_uniq⟩
  -- 10. Define track using y.out and prove representative independence + center value
  let ζ_of : ∀ y ∈ V_tr, ℂ := fun y hy => (hex_rep y hy y.out (Quotient.out_eq y)).choose
  let track : ThickenedMapSpace J β α → (pd i₀).Q.T := fun y =>
    if hy : y ∈ V_tr then (trivs i₀).Φ (baseMap pd i₀ y, ζ_of y hy) else p_i i₀
  have htrack_rep : ∀ y (hy : y ∈ V_tr) (r : StableThickened J β α) (hr : r.classOf = y),
      ∃ z : r.val.domain.curve.C,
        (pd i₀).u (r.val.φ i₀ z) ∈ W_p ∧
        (pd i₀).u (r.val.φ i₀ z) = track y ∧
        r.val.u z ∈ D.interior ∧
        (∀ z' : r.val.domain.curve.C,
          (pd i₀).u (r.val.φ i₀ z') ∈ W_p → r.val.u z' ∈ D.carrier → z' = z) ∧
        (z ∉ specialPoints r.val.domain →
          Function.Surjective (normalDerivative D r.val.domain r.val.u z)) := by
    intro y hy r hr
    obtain ⟨_, z_out, hz_out_uφ, hz_out_Wp, hz_out_int, hz_out_uniq, _⟩ :=
      (hex_rep y hy y.out (Quotient.out_eq y)).choose_spec
    obtain ⟨iso⟩ := Quotient.exact (hr.trans (Quotient.out_eq y).symm)
    let z : r.val.domain.curve.C := iso.hom.hom.symm z_out
    have hu_z : r.val.u z = y.out.val.u z_out := by
      have := iso.u_eq z; simpa [z] using this
    have hφ_z : r.val.φ i₀ z = y.out.val.φ i₀ z_out := by
      have := iso.φ_eq i₀ z; simpa [z] using this
    have huniq : ∀ z' : r.val.domain.curve.C,
        (pd i₀).u (r.val.φ i₀ z') ∈ W_p → r.val.u z' ∈ D.carrier → z' = z := by
      intro z' hz'_Wp hz'_car
      have h1 : iso.hom.hom z' = z_out :=
        hz_out_uniq (iso.hom.hom z') (by rwa [← iso.φ_eq i₀ z']) (by rwa [← iso.u_eq z'])
      exact iso.hom.hom.injective (by simpa [z] using h1)
    refine ⟨z, by rw [hφ_z]; exact hz_out_Wp, ?_, by rw [hu_z]; exact hz_out_int, huniq, ?_⟩
    · dsimp only [track]; rw [dif_pos hy, hφ_z]; exact hz_out_uφ
    · intro hz_ns
      obtain ⟨_, z₂, _, hz₂_Wp, hz₂_int, _, hz₂_surj, _⟩ := (hex_rep y hy r hr).choose_spec
      have h2 : z₂ = z := huniq z₂ hz₂_Wp hz₂_int.1
      rw [← h2] at hz_ns ⊢
      exact hz₂_surj hz_ns
  have htrack_a : track a.classOf = p_i i₀ := by
    obtain ⟨z, hz_Wp, hz_eq, hz_int', hz_uniq, _⟩ := htrack_rep a.classOf ha_Vtr a rfl
    have hza : z_a = z := hz_uniq z_a hp_mem_Wp hx_car
    rw [← hz_eq, ← hza]
  -- 11. Continuity of track on V_tr via shifted exists_unique_transverse_zero + perturbed_c1_close_at_rep
  have htrack_cont : ContinuousOn track V_tr := by
    rw [_root_.continuousOn_iff]
    intro y₁ hy₁ O_T hOT_open hty₁_OT
    let r₁ := y₁.out
    have hr₁_eq : r₁.classOf = y₁ := Quotient.out_eq y₁
    have hr₁_Va : r₁.classOf ∈ V_a := hr₁_eq ▸ hy₁.1
    have hb₁_all := hVa_bases y₁ hy₁.1
    have hb₁_U : ∀ i : ι, baseMap pd i r₁.classOf ∈ (trivs i).U_B := fun i => hr₁_eq ▸ (hb₁_all i).1
    have hb₁_tgt : ∀ i : ι, baseMap pd i r₁.classOf ∈ (pd i).f.target := fun i => hr₁_eq ▸ (hb₁_all i).2.1
    have hb₁_cb : ∀ i : ι, baseMap pd i r₁.classOf ∈
        (chartAt (BaseModel g (n + (α i).r)) (pd i).b₀).source := fun i => hr₁_eq ▸ (hb₁_all i).2.2
    have hex_κ₁ : ∀ i : ι, ∃ κ : MarkedCurve.Iso r₁.val.domain
        (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (baseMap pd i r₁.classOf)).val),
        ∀ x, (pd i).u (r₁.val.φ i x) = ((pd i).Q.realise (baseMap pd i r₁.classOf) (κ.hom x)).val :=
      fun i => exists_fibre_iso pd i (hVtr_sub (hr₁_eq ▸ hy₁)) r₁ rfl
    let κ₁_i := fun i => (hex_κ₁ i).choose
    have hκ₁_i := fun i => (hex_κ₁ i).choose_spec
    obtain ⟨hmaps₁_c, hmaps₁_i, hv₁_sm, _⟩ := hVa_close r₁ hr₁_Va (hb₁_U i₀) (κ₁_i i₀) (hκ₁_i i₀)
    let ζ₁ : ℂ := ζ_of y₁ hy₁
    have hspec₁ := (hex_rep y₁ hy₁ r₁ hr₁_eq).choose_spec
    have hζ₁_lt : ‖ζ₁‖ < r_p / 2 := hspec₁.1
    obtain ⟨hζ₁_zero, hζ₁_surj, _⟩ := hspec₁.2.choose_spec.2.2.2.2.2 (hb₁_U i₀) (κ₁_i i₀) (hκ₁_i i₀)
    have hty₁_eq : track y₁ = (trivs i₀).Φ (baseMap pd i₀ y₁, ζ₁) := by
      dsimp only [track]; rw [dif_pos hy₁]
    have hζ₁_R₂ : ‖ζ₁‖ < R₂ := lt_of_lt_of_le hζ₁_lt (by linarith [hrp_le_r₀, hr₀_lt_R₂])
    have hζ₁_R : ζ₁ ∈ ball (0 : ℂ) (trivs i₀).R := by
      rw [mem_ball_zero_iff]; linarith [hR₂_lt, hR₁_lt, hReval_lt]
    -- Open product neighborhood U₁ × ball ζ₁ ρ₁ mapping under Φ into O_T
    have hΦ_OT : IsOpen (((trivs i₀).U_B ×ˢ ball (0 : ℂ) (trivs i₀).R) ∩ (trivs i₀).Φ ⁻¹' O_T) :=
      (trivs i₀).Φ_cont.isOpen_inter_preimage ((trivs i₀).U_B_open.prod isOpen_ball) hOT_open
    obtain ⟨U₁, B₁, hU₁_open, hB₁_open, hb₁_U₁, hζ₁_B₁, hUB₁_sub⟩ :=
      isOpen_prod_iff.mp hΦ_OT (baseMap pd i₀ y₁) ζ₁
        ⟨⟨(hb₁_all i₀).1, hζ₁_R⟩, by show (trivs i₀).Φ (baseMap pd i₀ y₁, ζ₁) ∈ O_T; rwa [← hty₁_eq]⟩
    obtain ⟨ρ₁', hρ₁'_pos, hρ₁'_sub⟩ := Metric.isOpen_iff.mp hB₁_open ζ₁ hζ₁_B₁
    let ρ₁ : ℝ := min ρ₁' (r_p / 2)
    have hρ₁_pos : 0 < ρ₁ := lt_min hρ₁'_pos (half_pos hrp_pos)
    have hρ₁_le_ρ₁' : ρ₁ ≤ ρ₁' := min_le_left _ _
    have hρ₁_le_half : ρ₁ ≤ r_p / 2 := min_le_right _ _
    -- Shifted map v₁_sh w = v₁ (ζ₁ + w) on ball 0 R_sh
    let R_sh : ℝ := (R₂ - ‖ζ₁‖) / 2
    have hRsh_pos : 0 < R_sh := half_pos (sub_pos.mpr hζ₁_R₂)
    have hsh_maps : ∀ w ∈ ball (0 : ℂ) R_sh, ζ₁ + w ∈ ball (0 : ℂ) R₂ := fun w hw => by
      rw [mem_ball_zero_iff] at hw ⊢
      calc ‖ζ₁ + w‖ ≤ ‖ζ₁‖ + ‖w‖ := norm_add_le _ _
        _ < ‖ζ₁‖ + R_sh := add_lt_add_left hw _
        _ < R₂ := by dsimp only [R_sh]; linarith
    let v₁ : ℂ → E := fun w =>
      if hw : w ∈ ball (0 : ℂ) (trivs i₀).R then
        c (r₁.val.u (domPt pd i₀ (trivs i₀) r₁ (baseMap pd i₀ r₁.classOf) (hb₁_U i₀) (κ₁_i i₀) w hw))
      else 0
    have hfd_shift : ∀ (v : ℂ → E), ContDiffOn ℝ ∞ v (ball 0 R₁) →
        ∀ w ∈ ball (0 : ℂ) R_sh,
          fderiv ℝ (fun u => v (ζ₁ + u)) w = fderiv ℝ v (ζ₁ + w) := fun v hv w hw => by
      have hzw : ζ₁ + w ∈ ball (0 : ℂ) R₁ := Metric.ball_subset_ball hR₂_lt.le (hsh_maps w hw)
      have hdv : DifferentiableAt ℝ v (ζ₁ + w) :=
        (hv.differentiableOn (by simp) _ hzw).differentiableAt (isOpen_ball.mem_nhds hzw)
      have h1 := (hdv.hasFDerivAt.comp w ((hasFDerivAt_id w).const_add ζ₁)).fderiv
      simpa [ContinuousLinearMap.comp_id] using h1
    have hv₁sh_cd : ContDiffOn ℝ 1 (fun w => v₁ (ζ₁ + w)) (ball 0 R_sh) :=
      (hv₁_sm.of_le (by simp)).comp (contDiffOn_const.add contDiffOn_id)
        (fun w hw => Metric.ball_subset_ball hR₂_lt.le (hsh_maps w hw))
    have hv₁sh_0 : p (v₁ (ζ₁ + 0)) = 0 := by rw [add_zero]; exact hζ₁_zero
    have hv₁sh_surj : Function.Surjective (p.comp (fderiv ℝ (fun w => v₁ (ζ₁ + w)) 0)) := by
      rw [hfd_shift v₁ hv₁_sm 0 (mem_ball_self hRsh_pos), add_zero]; exact hζ₁_surj
    obtain ⟨r_sh, η_sh, C_sh, hrsh_pos, _, hηsh_pos, hCsh_pos, htr_sh⟩ :=
      exists_unique_transverse_zero p (fun w => v₁ (ζ₁ + w)) hRsh_pos hv₁sh_cd hv₁sh_0 hv₁sh_surj
    let η₁ : ℝ := min η_sh (min ρ₁ r_sh / (2 * C_sh * Pnorm))
    have hη₁_pos : 0 < η₁ := lt_min hηsh_pos (by
      have : 0 < min ρ₁ r_sh := lt_min hρ₁_pos hrsh_pos
      positivity)
    have hη₁_le_sh : η₁ ≤ η_sh := min_le_left _ _
    have hη₁_le_rho : η₁ ≤ min ρ₁ r_sh / (2 * C_sh * Pnorm) := min_le_right _ _
    obtain ⟨V₁, hV₁_open, hr₁_V₁, _, _, hV₁_close⟩ :=
      perturbed_c1_close_at_rep hC1 gm pd i₀ trivs c hc_atlas r₁ (hVtr_sub (hr₁_eq ▸ hy₁))
        hb₁_U hb₁_tgt hb₁_cb κ₁_i hκ₁_i hR₂_pos hR₂_lt hR₁_lt hReval_lt
        hmaps₁_c hmaps₁_i hη₁_pos
    let V_nbhd : Set (ThickenedMapSpace J β α) :=
      V₁ ∩ (V_patch pd ∩ baseMap pd i₀ ⁻¹' U₁)
    have hVnbhd_open : IsOpen V_nbhd :=
      hV₁_open.inter ((continuousOn_baseMap gm pd i₀).isOpen_inter_preimage (isOpen_V_patch gm pd) hU₁_open)
    have hy₁_Vnbhd : y₁ ∈ V_nbhd := ⟨hr₁_eq ▸ hr₁_V₁, hVtr_sub hy₁, hb₁_U₁⟩
    refine ⟨V_nbhd, hVnbhd_open, hy₁_Vnbhd, ?_⟩
    rintro y ⟨⟨hy_V₁, _, hy_U₁⟩, hy_Vtr⟩
    let r := y.out
    have hr_eq : r.classOf = y := Quotient.out_eq y
    have hb_U : baseMap pd i₀ r.classOf ∈ (trivs i₀).U_B := hr_eq ▸ (hVa_bases y hy_Vtr.1 i₀).1
    obtain ⟨κ_r, hκ_r⟩ := exists_fibre_iso pd i₀ (hVtr_sub (hr_eq ▸ hy_Vtr)) r rfl
    obtain ⟨_, _, hv_r_sm, hv_r_close⟩ := hV₁_close r (hr_eq ▸ hy_V₁) hb_U κ_r hκ_r
    let v_r : ℂ → E := fun w =>
      if hw : w ∈ ball (0 : ℂ) (trivs i₀).R then
        c (r.val.u (domPt pd i₀ (trivs i₀) r (baseMap pd i₀ r.classOf) hb_U κ_r w hw))
      else 0
    have hvrsh_cd : ContDiffOn ℝ 1 (fun w => v_r (ζ₁ + w)) (ball 0 R_sh) :=
      (hv_r_sm.of_le (by simp)).comp (contDiffOn_const.add contDiffOn_id)
        (fun w hw => Metric.ball_subset_ball hR₂_lt.le (hsh_maps w hw))
    obtain ⟨w_y, _, hwy_zero, hwy_norm, _, _⟩ :=
      htr_sh (fun w => v_r (ζ₁ + w)) hvrsh_cd
        (fun w hw => lt_of_lt_of_le (hv_r_close (ζ₁ + w) (hsh_maps w hw)).1 hη₁_le_sh)
        (fun w hw => by
          rw [hfd_shift v_r hv_r_sm w hw, hfd_shift v₁ hv₁_sm w hw]
          exact lt_of_lt_of_le (hv_r_close (ζ₁ + w) (hsh_maps w hw)).2 hη₁_le_sh)
    have hwy_lt : ‖w_y‖ < ρ₁ := by
      have hpv : p (v_r (ζ₁ + 0)) = p (v_r ζ₁ - v₁ ζ₁) := by
        rw [add_zero, map_sub, hζ₁_zero, sub_zero]
      have h0_lt : ‖v_r ζ₁ - v₁ ζ₁‖ < η₁ := (hv_r_close ζ₁ (mem_ball_zero_iff.mpr hζ₁_R₂)).1
      calc ‖w_y‖ ≤ C_sh * ‖p (v_r (ζ₁ + 0))‖ := hwy_norm
        _ = C_sh * ‖p (v_r ζ₁ - v₁ ζ₁)‖ := by rw [hpv]
        _ ≤ C_sh * (‖p‖ * ‖v_r ζ₁ - v₁ ζ₁‖) :=
            mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (le_of_lt hCsh_pos)
        _ < C_sh * (Pnorm * η₁) := by
            refine mul_lt_mul_of_pos_left ?_ hCsh_pos
            calc ‖p‖ * ‖v_r ζ₁ - v₁ ζ₁‖ ≤ Pnorm * ‖v_r ζ₁ - v₁ ζ₁‖ :=
                  mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
              _ < Pnorm * η₁ := mul_lt_mul_of_pos_left h0_lt hPnorm_pos
        _ ≤ C_sh * (Pnorm * (min ρ₁ r_sh / (2 * C_sh * Pnorm))) := by
            refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hCsh_pos)
            exact mul_le_mul_of_nonneg_left hη₁_le_rho (le_of_lt hPnorm_pos)
        _ = min ρ₁ r_sh / 2 := by field_simp; ring
        _ < ρ₁ := by linarith [min_le_left ρ₁ r_sh, hρ₁_pos]
    have hsum_cl : ζ₁ + w_y ∈ closedBall (0 : ℂ) r₀ := by
      rw [mem_closedBall_zero_iff]
      calc ‖ζ₁ + w_y‖ ≤ ‖ζ₁‖ + ‖w_y‖ := norm_add_le _ _
        _ ≤ r_p / 2 + ρ₁ := add_le_add (le_of_lt hζ₁_lt) (le_of_lt hwy_lt)
        _ ≤ r_p / 2 + r_p / 2 := add_le_add_left hρ₁_le_half _
        _ = r_p := add_halves r_p
        _ ≤ r₀ := hrp_le_r₀
    have hspec_y := (hex_rep y hy_Vtr r hr_eq).choose_spec
    have huniq_y := (hspec_y.2.choose_spec.2.2.2.2.2 hb_U κ_r hκ_r).2.2
    have hζy_eq : ζ_of y hy_Vtr = ζ₁ + w_y := (huniq_y (ζ₁ + w_y) hsum_cl hwy_zero).symm
    have hζy_B₁ : ζ_of y hy_Vtr ∈ B₁ := by
      apply hρ₁'_sub
      rw [mem_ball, dist_eq_norm, hζy_eq, add_sub_cancel_left]
      exact lt_of_lt_of_le hwy_lt hρ₁_le_ρ₁'
    show track y ∈ O_T
    dsimp only [track]; rw [dif_pos hy_Vtr]
    have hpair : (baseMap pd i₀ y, ζ_of y hy_Vtr) ∈ U₁ ×ˢ B₁ := ⟨hy_U₁, hζy_B₁⟩
    exact (hUB₁_sub hpair).2
  exact ⟨W_p, V_tr, track, hWp_open, hp_mem_Wp, hWp_sub_req, hVtr_open, ha_Vtr, hVtr_sub,
    htrack_cont, htrack_a, htrack_rep⟩

end ImplicitAtlas.Impl.Full.GW.ChartLaws.Track
end

