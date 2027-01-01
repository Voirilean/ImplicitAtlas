import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple.MovingPts

/-!
# Construction and Continuity of `toTuple`

Defines `toTupleOf geom pde mp` from the smooth geometric family `(b, κ, U)` and moving incidence
points `mp`, verifies the center and coordinate identities, and proves continuity on an open
neighborhood `B_cont ⊆ mp.B_pts` of `0` with respect to the `GWTuple` topology (including the
Hausdorff graph topology).
-/

noncomputable section
open scoped Manifold ContDiff Topology Classical
open Set Filter Metric
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.DM
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.BanachCoreOpStages
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Triv

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple

set_option maxHeartbeats 2000000

section Continuity

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
  [τR : TopologicalSpace ↥(locus J β α)]
  {x : ↥(locus J β α)} {setup : SmoothSliceSetup x} {triv : SmoothFibreTriv setup}

/-- Extensionality lemma for `AN.GWTuple setup.S.input`. -/
lemma gwTuple_ext {t₁ t₂ : AN.GWTuple setup.S.input}
    (hb : t₁.base = t₂.base)
    (hm : ∀ (q₁ : setup.S.P.F.fibre t₁.base) (q₂ : setup.S.P.F.fibre t₂.base),
      q₁.val = q₂.val → t₁.map q₁ = t₂.map q₂)
    (hp : ∀ i, (t₁.pts i).val = (t₂.pts i).val)
    (hparam : t₁.param = t₂.param) : t₁ = t₂ := by
  cases t₁; cases t₂
  dsimp at hb hm hp hparam
  subst hb; subst hparam
  congr 1
  · funext q; exact hm q q rfl
  · funext i; exact Subtype.ext (hp i)

/-- The candidate solution tuple map `toTupleOf geom pde mp`. -/
def toTupleOf (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    (w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :
    AN.GWTuple setup.S.input where
  base := geom.b w
  map z := geom.U (w, z.val)
  pts i :=
    if hw : w ∈ mp.B_pts then ⟨mp.pts w i, mp.pts_proj w hw i⟩
    else (setup.S.P.geom.norm (geom.b w)).ν
      (Classical.choice (setup.S.P.geom.norm (geom.b w)).surface.nonempty)
  param := setup.S.coeff.symm (geom.κ w)

lemma toTupleOf_base (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    (w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :
    (toTupleOf geom pde mp w).base = geom.b w := rfl

lemma toTupleOf_param (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    (w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) :
    setup.S.coeff (toTupleOf geom pde mp w).param = geom.κ w :=
  setup.S.coeff.apply_symm_apply (geom.κ w)

lemma toTupleOf_map (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    (w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
    (z : setup.S.P.F.fibre (toTupleOf geom pde mp w).base) :
    (toTupleOf geom pde mp w).map z = geom.U (w, z.val) := rfl

lemma toTupleOf_pts (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    {w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E} (hw : w ∈ mp.B_pts)
    (i : Fin (∑ j, (α j).r)) :
    ((toTupleOf geom pde mp w).pts i).val = mp.pts w i := by
  simp only [toTupleOf, dif_pos hw]

lemma toTupleOf_zero (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde) :
    toTupleOf geom pde mp 0 = setup.S.center := by
  apply gwTuple_ext
  · exact b_zero geom
  · intro q₁ q₂ hq
    show geom.U (0, q₁.val) = setup.S.center.map q₂
    rw [hq]
    exact U_zero geom q₂
  · intro i
    rw [toTupleOf_pts geom pde mp mp.zero_mem_B_pts i]
    exact mp.pts_zero i
  · show setup.S.coeff.symm (geom.κ 0) = setup.S.coeff.symm setup.a.val.param
    rw [κ_zero geom]

/-- Continuity of the parameter coordinate `w ↦ setup.S.coeff.symm (geom.κ w)`. -/
private lemma continuous_toTuple_param (geom : SmoothBanachOpGeom setup triv) :
    Continuous (fun w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E =>
      setup.S.coeff.symm (geom.κ w)) := by
  let e_EM : setup.S.E ≃ₗ[ℝ] setup.M.E := setup.S.coeff.trans setup.M.coeff.symm
  haveI : FiniteDimensional ℝ setup.M.E := e_EM.finiteDimensional
  let L : setup.M.E →ₗ[ℝ] setup.S.E :=
    setup.S.coeff.symm.toLinearMap.comp setup.M.coeff.toLinearMap
  have heq : (fun w : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E =>
      setup.S.coeff.symm (geom.κ w)) =
      fun w => L (setup.M.coeff.symm setup.a.val.param + w.2.2) := by
    funext w; simp only [L, geom.κ_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [heq]
  exact L.continuous_of_finiteDimensional.comp
    (continuous_const.add (continuous_snd.comp continuous_snd))

/-- Continuity of the graph map `w ↦ (toTupleOf geom pde mp w).graph` in the Hausdorff
topology on `B_cont := mp.B_pts ∩ geom.b ⁻¹' B_sm`. -/
private lemma continuousOn_toTuple_graph (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde)
    {B_sm : Set setup.S.P.B} (hB_sm_open : IsOpen B_sm)
    (hB_sm : ∀ b ∈ B_sm, ∀ q : setup.S.P.F.fibre b,
      q.val ∈ setup.S.P.F.smoothLocus
        𝓘(ℝ, BaseModel g (n + setup.S.stab.ℓ))
        𝓘(ℝ, TotalModel g (n + setup.S.stab.ℓ))) :
    @ContinuousOn (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E)
      (Set (setup.S.P.T × X)) _ setup.S.metric.hausdorffTopology
      (fun w => (toTupleOf geom pde mp w).graph)
      (mp.B_pts ∩ geom.b ⁻¹' B_sm) := by
  let E_tot := BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E
  let gm := setup.S.metric
  let B_cont : Set E_tot := mp.B_pts ∩ geom.b ⁻¹' B_sm
  have hb_cont : ContinuousOn geom.b mp.B_pts :=
    geom.contMDiffOn_b.continuousOn.mono (mp.B_pts_sub.trans pde.B_pde_sub)
  have hB_cont_open : IsOpen B_cont :=
    hb_cont.isOpen_inter_preimage mp.isOpen_B_pts hB_sm_open
  haveI : T2Space setup.S.P.B := setup.S.P.geom.base_hausdorff
  haveI : LocallyCompactSpace setup.S.P.B :=
    ChartedSpace.locallyCompactSpace (BaseModel g (n + setup.S.stab.ℓ)) setup.S.P.B
  have hproper : IsProperMap setup.S.P.F.proj :=
    isProperMap_iff_isCompact_preimage.mpr
      ⟨setup.S.P.F.proj_continuous, fun K hK => setup.S.P.proper K hK⟩
  letI : TopologicalSpace (Set (setup.S.P.T × X)) := gm.hausdorffTopology
  intro w₀ hw₀
  rw [continuousWithinAt_iff_continuousAt (hB_cont_open.mem_nhds hw₀)]
  change Tendsto (fun w => (toTupleOf geom pde mp w).graph) (𝓝 w₀)
    (@nhds (Set (setup.S.P.T × X)) gm.hausdorffTopology (toTupleOf geom pde mp w₀).graph)
  letI : PseudoEMetricSpace (Set (setup.S.P.T × X)) := gm.setPseudoEMetric
  rw [EMetric.tendsto_nhds]
  intro ε hε
  let η₀ : ENNReal := min (ε / 2) 1
  have hη₀_pos : 0 < η₀ := lt_min (ENNReal.half_pos hε.ne') zero_lt_one
  have hη₀_lt : η₀ < ε := by
    by_cases htop : ε = ⊤
    · subst htop; exact lt_of_le_of_lt (min_le_right _ _) ENNReal.one_lt_top
    · exact lt_of_le_of_lt (min_le_left _ _) (ENNReal.half_lt_self hε.ne' htop)
  let η : ENNReal := η₀ / 2
  have hη_pos : 0 < η := ENNReal.half_pos hη₀_pos.ne'
  have hη_add_lt : η + η < ε := by rwa [ENNReal.add_halves]
  have hloc : ∀ q₀ : setup.S.P.F.fibre (geom.b w₀),
      ∃ (W_q : Set E_tot) (O_q : Set setup.S.P.T) (σ_q : E_tot → setup.S.P.T),
        IsOpen W_q ∧ w₀ ∈ W_q ∧ W_q ⊆ B_cont ∧
        IsOpen O_q ∧ q₀.val ∈ O_q ∧
        (∀ w ∈ W_q, ∀ q : setup.S.P.F.fibre (geom.b w), q.val ∈ O_q →
          (letI := gm.metric;
            edist (q.val, geom.U (w, q.val)) (q₀.val, geom.U (w₀, q₀.val)) < η)) ∧
        (∀ w ∈ W_q, setup.S.P.F.proj (σ_q w) = geom.b w ∧ σ_q w ∈ O_q) := by
    intro q₀
    obtain ⟨N_ext, G, hmemN, hG_open, hG_c1, hG_eq⟩ :=
      geom.extends_on w₀ (pde.B_pde_sub (mp.B_pts_sub hw₀.1)) q₀.val q₀.property
    obtain ⟨Jtriv⟩ :=
      exists_jointFibreTriv setup.S.P (geom.b w₀) q₀.val q₀.property (hB_sm (geom.b w₀) hw₀.2 q₀)
    have hball_open : IsOpen {z : setup.S.P.T × X |
        (letI := gm.metric; edist z (q₀.val, G (w₀, q₀.val)) < η)} := by
      have ho := @EMetric.isOpen_ball _ gm.metric.toPseudoEMetricSpace (q₀.val, G (w₀, q₀.val)) η
      rwa [gm.compatible] at ho
    have hpair_cont : ContinuousAt (fun p : E_tot × setup.S.P.T => (p.2, G p)) (w₀, q₀.val) :=
      continuousAt_snd.prod (hG_c1.continuousOn.continuousAt (hG_open.mem_nhds hmemN))
    have hpre_nhds : (N_ext ∩ (fun p : E_tot × setup.S.P.T => (p.2, G p)) ⁻¹'
        {z | (letI := gm.metric; edist z (q₀.val, G (w₀, q₀.val)) < η)}) ∈ 𝓝 (w₀, q₀.val) :=
      Filter.inter_mem (hG_open.mem_nhds hmemN)
        (hpair_cont (hball_open.mem_nhds (by letI := gm.metric; simpa using hη_pos)))
    rw [mem_nhds_prod_iff] at hpre_nhds
    obtain ⟨W₁, hW₁, O₁, hO₁, hWO⟩ := hpre_nhds
    obtain ⟨W₂, hW₂_sub, hW₂_open, hw₀_W₂⟩ := _root_.mem_nhds_iff.mp hW₁
    obtain ⟨O_q, hOq_sub, hOq_open, hq₀_Oq⟩ := _root_.mem_nhds_iff.mp hO₁
    let σ_q : E_tot → setup.S.P.T := fun w => Jtriv.Φ (geom.b w, (0 : ℂ))
    have hσ_cont : ContinuousAt σ_q w₀ := by
      have hΦ_at : ContinuousAt Jtriv.Φ (geom.b w₀, (0 : ℂ)) :=
        Jtriv.Φ_cont.continuousAt
          ((Jtriv.U_B_open.prod isOpen_ball).mem_nhds ⟨Jtriv.b₀_mem, mem_ball_self Jtriv.R_pos⟩)
      have hb_at : ContinuousAt geom.b w₀ :=
        hb_cont.continuousAt (mp.isOpen_B_pts.mem_nhds hw₀.1)
      exact ContinuousAt.comp (g := Jtriv.Φ) (f := fun w => (geom.b w, (0 : ℂ)))
        hΦ_at (hb_at.prod continuousAt_const)
    have hσ_mem : {w : E_tot | geom.b w ∈ Jtriv.U_B ∧ σ_q w ∈ O_q} ∈ 𝓝 w₀ :=
      Filter.inter_mem
        ((hb_cont.continuousAt (mp.isOpen_B_pts.mem_nhds hw₀.1))
          (Jtriv.U_B_open.mem_nhds Jtriv.b₀_mem))
        (hσ_cont (hOq_open.mem_nhds (by simpa [σ_q, Jtriv.Φ_center] using hq₀_Oq)))
    obtain ⟨W₃, hW₃_sub, hW₃_open, hw₀_W₃⟩ := _root_.mem_nhds_iff.mp hσ_mem
    let W_q : Set E_tot := B_cont ∩ W₂ ∩ W₃
    refine ⟨W_q, O_q, σ_q, (hB_cont_open.inter hW₂_open).inter hW₃_open,
      ⟨⟨hw₀, hw₀_W₂⟩, hw₀_W₃⟩, fun _ hw => hw.1.1, hOq_open, hq₀_Oq, ?_, ?_⟩
    · intro w hw q hq
      have hpair := hWO (mk_mem_prod (hW₂_sub hw.1.2) (hOq_sub hq))
      have hG0 : G (w₀, q₀.val) = geom.U (w₀, q₀.val) :=
        hG_eq (w₀, q₀.val) hmemN (pde.B_pde_sub (mp.B_pts_sub hw₀.1)) q₀.property
      have hGw : G (w, q.val) = geom.U (w, q.val) :=
        hG_eq (w, q.val) hpair.1 (pde.B_pde_sub (mp.B_pts_sub hw.1.1.1)) q.property
      rw [← hG0, ← hGw]
      exact hpair.2
    · intro w hw
      have h3 := hW₃_sub hw.2
      exact ⟨Jtriv.Φ_proj (geom.b w) h3.1 0 (mem_ball_self Jtriv.R_pos), h3.2⟩
  choose W_q O_q σ_q hWq_open hw₀_Wq hWq_sub hOq_open hq₀_Oq hWq_edist hWq_σ using hloc
  have hfib_comp : IsCompact (setup.S.P.F.fibre (geom.b w₀)) :=
    setup.S.P.proper {geom.b w₀} isCompact_singleton
  obtain ⟨s, hs⟩ := hfib_comp.elim_finite_subcover O_q hOq_open
    (fun q hq => mem_iUnion.mpr ⟨⟨q, hq⟩, hq₀_Oq ⟨q, hq⟩⟩)
  let O_all : Set setup.S.P.T := ⋃ q₀ ∈ s, O_q q₀
  have hO_all_open : IsOpen O_all := isOpen_biUnion fun q₀ _ => hOq_open q₀
  let V_fib : Set setup.S.P.B := (setup.S.P.F.proj '' O_allᶜ)ᶜ
  have hV_fib_open : IsOpen V_fib :=
    (hproper.isClosedMap _ hO_all_open.isClosed_compl).isOpen_compl
  have hw₀_Vfib : geom.b w₀ ∈ V_fib := by
    rintro ⟨q, hq_not, hq_proj⟩
    exact hq_not (hs hq_proj)
  let W_all : Set E_tot := (B_cont ∩ geom.b ⁻¹' V_fib) ∩ ⋂ q₀ ∈ s, W_q q₀
  have hW_all_open : IsOpen W_all :=
    ((hb_cont.mono inter_subset_left).isOpen_inter_preimage hB_cont_open hV_fib_open).inter
      (isOpen_biInter_finset fun q₀ _ => hWq_open q₀)
  have hw₀_Wall : w₀ ∈ W_all :=
    ⟨⟨hw₀, hw₀_Vfib⟩, mem_iInter₂.mpr fun q₀ _ => hw₀_Wq q₀⟩
  filter_upwards [hW_all_open.mem_nhds hw₀_Wall] with w hw
  have hle : gm.hausdorffEdist (toTupleOf geom pde mp w).graph (toTupleOf geom pde mp w₀).graph ≤
      η + η := by
    letI := gm.metric
    refine EMetric.hausdorffEdist_le_of_mem_edist ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have hq_Oall : q.val ∈ O_all := by
        by_contra hnot
        exact hw.1.2 ⟨q.val, hnot, q.property⟩
      obtain ⟨q₀, hq₀_s, hq_Oq₀⟩ := mem_iUnion₂.mp hq_Oall
      have hd := hWq_edist q₀ w (mem_iInter₂.mp hw.2 q₀ hq₀_s) q hq_Oq₀
      exact ⟨(q₀.val, geom.U (w₀, q₀.val)), ⟨q₀, rfl⟩, hd.le.trans le_self_add⟩
    · rintro _ ⟨q, rfl⟩
      obtain ⟨q₀, hq₀_s, hq_Oq₀⟩ := mem_iUnion₂.mp (hs q.property)
      have hw_Wq₀ : w ∈ W_q q₀ := mem_iInter₂.mp hw.2 q₀ hq₀_s
      have hσ := hWq_σ q₀ w hw_Wq₀
      let qw : setup.S.P.F.fibre (geom.b w) := ⟨σ_q q₀ w, hσ.1⟩
      have hd1 := hWq_edist q₀ w₀ (hw₀_Wq q₀) q hq_Oq₀
      have hd2 := hWq_edist q₀ w hw_Wq₀ qw hσ.2
      refine ⟨(qw.val, geom.U (w, qw.val)), ⟨qw, rfl⟩, ?_⟩
      calc edist (q.val, geom.U (w₀, q.val)) (qw.val, geom.U (w, qw.val))
          ≤ edist (q.val, geom.U (w₀, q.val)) (q₀.val, geom.U (w₀, q₀.val)) +
              edist (q₀.val, geom.U (w₀, q₀.val)) (qw.val, geom.U (w, qw.val)) :=
            edist_triangle _ _ _
        _ = edist (q.val, geom.U (w₀, q.val)) (q₀.val, geom.U (w₀, q₀.val)) +
              edist (qw.val, geom.U (w, qw.val)) (q₀.val, geom.U (w₀, q₀.val)) := by
            rw [edist_comm (q₀.val, geom.U (w₀, q₀.val))]
        _ ≤ η + η := add_le_add hd1.le hd2.le
  exact lt_of_le_of_lt hle hη_add_lt

/-- Continuity criterion into `AN.GWTuple I` factored through an abstract `I` to avoid
unfolding `setup.S.input` during `TopologicalSpace` unification. -/
private lemma continuous_gwTuple_of {Y : Type*} [TopologicalSpace Y]
    {EX X : Type} [NormedAddCommGroup EX] [NormedSpace ℝ EX]
    [TopologicalSpace X] [ChartedSpace EX X]
    {EM Mbar : Type} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace Mbar] [ChartedSpace EM Mbar]
    {EC C : Type} [NormedAddCommGroup EC] [NormedSpace ℝ EC]
    [TopologicalSpace C] [ChartedSpace EC C]
    {n ℓ r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : AN.GWLocalInput 𝓘(ℝ, EX) X 𝓘(ℝ, EM) Mbar 𝓘(ℝ, EC) C n ℓ r E}
    {f : Y → AN.GWTuple I}
    (hb : Continuous fun y => (f y).base)
    (hg : @Continuous Y (Set (C × X)) _ I.graphMetric.hausdorffTopology fun y => (f y).graph)
    (hp : Continuous fun y => fun i => ((f y).pts i).1)
    (he : Continuous fun y => (f y).param) : Continuous f := by
  rw [continuous_iff_le_induced]
  change ‹TopologicalSpace Y› ≤ TopologicalSpace.induced f
    (TopologicalSpace.induced AN.GWTuple.base inferInstance ⊓
     TopologicalSpace.induced AN.GWTuple.graph I.graphMetric.hausdorffTopology ⊓
     TopologicalSpace.induced (fun t : AN.GWTuple I => fun i => (t.pts i).1) inferInstance ⊓
     TopologicalSpace.induced AN.GWTuple.param inferInstance)
  simp only [induced_inf, induced_compose]
  refine le_inf (le_inf (le_inf ?_ ?_) ?_) ?_
  · exact continuous_iff_le_induced.mp hb
  · letI : TopologicalSpace (Set (C × X)) := I.graphMetric.hausdorffTopology
    exact continuous_iff_le_induced.mp hg
  · exact continuous_iff_le_induced.mp hp
  · exact continuous_iff_le_induced.mp he

/-- Open neighborhood `B_cont ⊆ mp.B_pts` of `0` on which `toTupleOf geom pde mp` is continuous. -/
theorem exists_open_toTuple_cont (geom : SmoothBanachOpGeom setup triv)
    (pde : SmoothBanachOpPde setup triv geom) (mp : MovingPtsData geom pde) :
    ∃ B_cont : Set (BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E),
      IsOpen B_cont ∧ (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_cont ∧
      B_cont ⊆ mp.B_pts ∧ ContinuousOn (toTupleOf geom pde mp) B_cont := by
  obtain ⟨B_sm, hB_sm_open, hs_Bsm, hB_sm⟩ := exists_open_smooth_base setup
  let B_cont := mp.B_pts ∩ geom.b ⁻¹' B_sm
  have hb_cont : ContinuousOn geom.b mp.B_pts :=
    geom.contMDiffOn_b.continuousOn.mono (mp.B_pts_sub.trans pde.B_pde_sub)
  have hB_cont_open : IsOpen B_cont :=
    hb_cont.isOpen_inter_preimage mp.isOpen_B_pts hB_sm_open
  have h0_Bcont : (0 : BaseModel g (n + setup.S.stab.ℓ) × setup.M.U × setup.M.E) ∈ B_cont := by
    refine ⟨mp.zero_mem_B_pts, ?_⟩
    show geom.b 0 ∈ B_sm
    rw [b_zero geom]; exact hs_Bsm
  refine ⟨B_cont, hB_cont_open, h0_Bcont, inter_subset_left, ?_⟩
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_gwTuple_of (I := setup.S.input) ?_ ?_ ?_ ?_
  · exact (hb_cont.mono inter_subset_left).restrict
  · letI : TopologicalSpace (Set (setup.S.P.T × X)) := setup.S.metric.hausdorffTopology
    exact (continuousOn_toTuple_graph geom pde mp hB_sm_open hB_sm).restrict
  · change Continuous fun w : ↥B_cont => fun i => ((toTupleOf geom pde mp w.1).pts i).1
    have hpts : (fun w : ↥B_cont => fun i => ((toTupleOf geom pde mp w.1).pts i).1) =
        fun w : ↥B_cont => fun i => mp.pts w.1 i := by
      funext w i; exact toTupleOf_pts geom pde mp w.2.1 i
    rw [hpts]
    exact continuous_pi fun i => ((mp.pts_cont i).mono inter_subset_left).restrict
  · exact (continuous_toTuple_param geom).continuousOn.restrict

end Continuity

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SmoothOrientChart.Banach.Sol.Core.Op.Tuple
