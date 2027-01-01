import ImplicitAtlas.Specs.Full.GW.SmoothOrientLocalBanachCoreStages
import ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre.Main

/-!
# `XT3_GW_LOCAL_BANACH_CORE_SLICE` — 局部平行移动邻域收缩与代表族构造

证明 `LocalBanachSliceStage`（Pardon B.13）：给定局部 `J`-复线性平行移动 `jt : LocalJTransport W J`
与三自由标记万有光滑曲线族 `triv : ThreeMarkChartFamily e x`，利用 `BanachTrivFibre.Main.proved`
给出的光滑纤维平凡化 `fd : SmoothFibreData triv`、中心纤维归一化曲面 `triv.r₀.val.domain.curve.N`
的紧性（管状引理）以及见证图 `e` 下的开球收缩，构造满足 `FixedOrderSliceFamily jt triv` 的
路径连通开邻域 `U ⊆ triv.U` 与落入平行移动域 `jt.Ω` 的局部光滑代表族。
-/

noncomputable section
open scoped Topology Manifold ContDiff
open Filter Set
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Full.GW.AtlasRegularityStages
open ImplicitAtlas.Full.GW.SmoothOrient ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchorStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalBanachCoreStages
open ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.EquivariantLocalStageBanachSplit

namespace ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchor.Banach.Core.Slice.Main

set_option maxHeartbeats 1200000

private lemma build_fixedOrderSliceFamily {g n m : ℕ} {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {X : Type} [TopologicalSpace X] [ChartedSpace V X]
    {W : ClosedSymplectic V X} {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    [TopologicalSpace ↥(locus J β α)]
    {e : ChartOf J β α m} {x : ↥(locus J β α)}
    (jt : LocalJTransport W J) (triv : ThreeMarkChartFamily e x)
    (fd : SmoothFibreData triv) :
    Nonempty (FixedOrderSliceFamily jt triv) := by
  classical
  -- Step 1: Smooth fibre parametrization q(z, p) and the two X-valued maps u₁, u₂.
  let q : ↥(locus J β α) × triv.r₀.val.domain.curve.N → triv.Q.T :=
    fun zp => fd.triv (triv.a_Q (e zp.1), zp.2)
  let u₁ : ↥(locus J β α) × triv.r₀.val.domain.curve.N → X :=
    fun zp => triv.U_Q (e zp.1, q zp)
  let u₂ : ↥(locus J β α) × triv.r₀.val.domain.curve.N → X :=
    fun zp => triv.r₀.val.u (triv.r₀.val.domain.curve.ν (triv.π_N (q zp)))
  have hfd_sub_src : fd.U ⊆ e.source := fd.U_sub.trans triv.U_sub
  have hae_cont : ContinuousOn (fun z => triv.a_Q (e z)) fd.U :=
    triv.contMDiffOn_a_Q.continuousOn.comp (e.continuousOn.mono hfd_sub_src)
      (fun z hz => triv.img_sub_O_Q ⟨z, fd.U_sub hz, rfl⟩)
  have hq_cont : ContinuousOn q (fd.U ×ˢ Set.univ) :=
    fd.contMDiffOn_triv.continuousOn.comp
      ((hae_cont.comp continuousOn_fst (fun zp hzp => hzp.1)).prod continuousOn_snd)
      (fun zp hzp => ⟨fd.img_sub_V_B zp.1 hzp.1, mem_univ _⟩)
  have hq_proj : ∀ z ∈ fd.U, ∀ p : triv.r₀.val.domain.curve.N,
      triv.Q.F.proj (q (z, p)) = triv.a_Q (e z) :=
    fun z hz p => fd.triv_proj (triv.a_Q (e z)) (fd.img_sub_V_B z hz) p
  -- Step 2: At z = x, q(x, p) agrees with the central fibre realisation, so u₁(x, p) = u₂(x, p).
  have hν_inj : Function.Injective triv.r₀.val.domain.curve.ν := fun a b h => by
    by_contra hne
    have hmem : triv.r₀.val.domain.curve.ν a ∈ triv.r₀.val.domain.curve.nodes :=
      ⟨a, b, hne, rfl, h.symm⟩
    rw [triv.r₀_smooth] at hmem
    exact hmem
  have hq_at_x : ∀ p : triv.r₀.val.domain.curve.N,
      q (x, p) = (triv.Q.realise (triv.a_Q (e x))
        (triv.iso₀.hom (triv.r₀.val.domain.curve.ν p))).val := by
    intro p
    obtain ⟨p', hp'ν, hp'triv⟩ := fd.triv_central (triv.r₀.val.domain.curve.ν p)
    have hpp : p' = p := hν_inj hp'ν
    subst hpp
    exact hp'triv
  have hu_eq_at_x : ∀ p : triv.r₀.val.domain.curve.N, u₁ (x, p) = u₂ (x, p) := by
    intro p
    have h1 : u₁ (x, p) = triv.r₀.val.u (triv.r₀.val.domain.curve.ν p) := by
      change triv.U_Q (e x, q (x, p)) = _
      rw [hq_at_x p, ← triv.r₀_u]
    have h2 : u₂ (x, p) = triv.r₀.val.u (triv.r₀.val.domain.curve.ν p) := by
      change triv.r₀.val.u (triv.r₀.val.domain.curve.ν (triv.π_N (q (x, p)))) = _
      rw [hq_at_x p, triv.π_N_central]
    exact h1.trans h2.symm
  -- Step 3: Continuity of u₁ and u₂ at every (x, p).
  have hq_contAt : ∀ p : triv.r₀.val.domain.curve.N, ContinuousAt q (x, p) := fun p =>
    hq_cont.continuousAt ((fd.isOpen_U.prod isOpen_univ).mem_nhds ⟨fd.mem_U, mem_univ p⟩)
  have hu₁_contAt : ∀ p : triv.r₀.val.domain.curve.N, ContinuousAt u₁ (x, p) := by
    intro p
    obtain ⟨N_ext, G, hmem_ext, hN_open, hG_c1, hG_eq⟩ :=
      triv.extends_on (e x) triv.mem_O_Q (q (x, p)) (hq_proj x fd.mem_U p)
    let φ : ↥(locus J β α) × triv.r₀.val.domain.curve.N → Par m × triv.Q.T :=
      fun zp => (e zp.1, q zp)
    have hφ_contAt : ContinuousAt φ (x, p) :=
      ((e.continuousOn.continuousAt (e.open_source.mem_nhds (hfd_sub_src fd.mem_U))).comp
        continuousAt_fst).prod (hq_contAt p)
    have hG_contAt : ContinuousAt G (φ (x, p)) :=
      hG_c1.continuousOn.continuousAt (hN_open.mem_nhds hmem_ext)
    have hGφ_contAt : ContinuousAt (fun zp => G (φ zp)) (x, p) := hG_contAt.comp hφ_contAt
    have heq_ev : (fun zp => G (φ zp)) =ᶠ[𝓝 (x, p)] u₁ := by
      filter_upwards [(fd.isOpen_U.prod isOpen_univ).mem_nhds ⟨fd.mem_U, mem_univ p⟩,
        hφ_contAt.eventually (hN_open.mem_nhds hmem_ext)] with zp hzpU hzpN
      exact hG_eq (φ zp) hzpN (triv.img_sub_O_Q ⟨zp.1, fd.U_sub hzpU.1, rfl⟩)
        (hq_proj zp.1 hzpU.1 zp.2)
    exact hGφ_contAt.congr heq_ev
  have hu₂_contAt : ∀ p : triv.r₀.val.domain.curve.N, ContinuousAt u₂ (x, p) := by
    intro p
    have hmem_WT : q (x, p) ∈ triv.W_T :=
      triv.fibre_sub_W_T (e x) triv.mem_O_Q (q (x, p)) (hq_proj x fd.mem_U p)
    have hπ_contAt : ContinuousAt triv.π_N (q (x, p)) :=
      triv.contMDiffOn_π_N.continuousOn.continuousAt (triv.isOpen_W_T.mem_nhds hmem_WT)
    have huν_cont : Continuous (fun y : triv.r₀.val.domain.curve.N =>
        triv.r₀.val.u (triv.r₀.val.domain.curve.ν y)) :=
      triv.r₀.val.smooth.continuous
    exact huν_cont.continuousAt.comp (hπ_contAt.comp (hq_contAt p))
  -- Step 4: Tube lemma over compact N to find an open neighborhood U_open ⊆ fd.U where
  -- both (u₁, u₂) and (u₂, u₁) land in jt.Ω for all p : N.
  let Ω_both : Set (↥(locus J β α) × triv.r₀.val.domain.curve.N) :=
    {zp | zp.1 ∈ fd.U ∧ (u₁ zp, u₂ zp) ∈ jt.Ω ∧ (u₂ zp, u₁ zp) ∈ jt.Ω}
  have hΩ_nhds : ∀ p : triv.r₀.val.domain.curve.N, Ω_both ∈ 𝓝 (x, p) := by
    intro p
    have h1 : ∀ᶠ zp in 𝓝 (x, p), zp.1 ∈ fd.U :=
      continuousAt_fst.eventually (fd.isOpen_U.mem_nhds fd.mem_U)
    have h2 : ∀ᶠ zp in 𝓝 (x, p), (u₁ zp, u₂ zp) ∈ jt.Ω :=
      ((hu₁_contAt p).prod (hu₂_contAt p)).eventually
        (jt.open_Ω.mem_nhds (by dsimp only; rw [hu_eq_at_x p]; exact jt.diag_mem _))
    have h3 : ∀ᶠ zp in 𝓝 (x, p), (u₂ zp, u₁ zp) ∈ jt.Ω :=
      ((hu₂_contAt p).prod (hu₁_contAt p)).eventually
        (jt.open_Ω.mem_nhds (by dsimp only; rw [hu_eq_at_x p]; exact jt.diag_mem _))
    filter_upwards [h1, h2, h3] with zp hz1 hz2 hz3
    exact ⟨hz1, hz2, hz3⟩
  have hbox : ∀ p : triv.r₀.val.domain.curve.N,
      ∃ (Up : Set ↥(locus J β α)) (Vp : Set triv.r₀.val.domain.curve.N),
        IsOpen Up ∧ x ∈ Up ∧ IsOpen Vp ∧ p ∈ Vp ∧ Up ×ˢ Vp ⊆ Ω_both := by
    intro p
    obtain ⟨U₀, hU₀, V₀, hV₀, hsub⟩ := mem_nhds_prod_iff.mp (hΩ_nhds p)
    exact ⟨interior U₀, interior V₀, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU₀,
      isOpen_interior, mem_interior_iff_mem_nhds.mpr hV₀,
      (Set.prod_mono interior_subset interior_subset).trans hsub⟩
  choose Up Vp hUp_open hx_Up hVp_open hp_Vp hbox_sub using hbox
  obtain ⟨s, hs_cov⟩ := isCompact_univ.elim_finite_subcover Vp hVp_open
    (fun p _ => mem_iUnion.mpr ⟨p, hp_Vp p⟩)
  let U_open : Set ↥(locus J β α) := fd.U ∩ ⋂ p ∈ s, Up p
  have hU_open_open : IsOpen U_open :=
    fd.isOpen_U.inter (isOpen_biInter_finset (fun p _ => hUp_open p))
  have hx_U_open : x ∈ U_open := ⟨fd.mem_U, mem_iInter₂.mpr (fun p _ => hx_Up p)⟩
  have hU_open_sub_fd : U_open ⊆ fd.U := inter_subset_left
  have hU_open_Ω : ∀ z ∈ U_open, ∀ p : triv.r₀.val.domain.curve.N,
      (u₁ (z, p), u₂ (z, p)) ∈ jt.Ω ∧ (u₂ (z, p), u₁ (z, p)) ∈ jt.Ω := by
    intro z hz p
    have hp_cov : p ∈ ⋃ p₀ ∈ s, Vp p₀ := hs_cov (mem_univ p)
    rcases mem_iUnion₂.mp hp_cov with ⟨p₀, hp₀s, hpV⟩
    have hzUp : z ∈ Up p₀ := (mem_iInter₂.mp hz.2) p₀ hp₀s
    have hmem : (z, p) ∈ Ω_both := hbox_sub p₀ ⟨hzUp, hpV⟩
    exact ⟨hmem.2.1, hmem.2.2⟩
  -- Step 5: Shrink U_open to a chart ball U = e.source ∩ e ⁻¹' Metric.ball (e x) δ so U is path-connected.
  have hU_open_sub_src : U_open ⊆ e.source := hU_open_sub_fd.trans hfd_sub_src
  have himg_open : IsOpen (e '' U_open) :=
    e.isOpen_image_of_subset_source hU_open_open hU_open_sub_src
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.mp himg_open (e x) ⟨x, hx_U_open, rfl⟩
  let U : Set ↥(locus J β α) := e.source ∩ e ⁻¹' Metric.ball (e x) δ
  have hU_open' : IsOpen U :=
    e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
  have hx_U : x ∈ U := ⟨hU_open_sub_src hx_U_open, Metric.mem_ball_self hδ_pos⟩
  have hU_nhds : U ∈ 𝓝 x := hU_open'.mem_nhds hx_U
  have hU_sub_U_open : U ⊆ U_open := by
    intro z hz
    obtain ⟨w, hw, hweq⟩ := hball_sub hz.2
    have hwz : w = z := e.injOn (hU_open_sub_src hw) hz.1 hweq
    rwa [← hwz]
  have hU_sub_fd : U ⊆ fd.U := hU_sub_U_open.trans hU_open_sub_fd
  have hU_sub_triv : U ⊆ triv.U := hU_sub_fd.trans fd.U_sub
  have hball_sub_tgt : Metric.ball (e x) δ ⊆ e.target :=
    hball_sub.trans (by
      rintro _ ⟨w, hw, rfl⟩
      exact e.map_source (hU_open_sub_src hw))
  have hU_eq_img : U = e.symm '' Metric.ball (e x) δ := by
    ext z
    constructor
    · intro hz
      exact ⟨e z, hz.2, e.left_inv hz.1⟩
    · rintro ⟨v, hv, rfl⟩
      have hvtgt : v ∈ e.target := hball_sub_tgt hv
      exact ⟨e.map_target hvtgt, by simpa only [mem_preimage, e.right_inv hvtgt] using hv⟩
  have hU_path : IsPathConnected U := by
    rw [hU_eq_img]
    exact ((convex_ball (e x) δ).isPathConnected ⟨e x, Metric.mem_ball_self hδ_pos⟩).image'
      (e.symm.continuousOn.mono hball_sub_tgt)
  -- Step 6: Construct representatives r z and domain isomorphisms iso z hz using triv.rep_on
  -- away from x, and triv.r₀ / triv.iso₀ at x and outside U.
  have hrep_spec : ∀ z ∈ U,
      ∃ (rz : StableThickened J β α)
        (hz_iso : MarkedCurve.Iso rz.val.domain
          (dropAux (n := n) (r := 3) (triv.Q.obj (triv.a_Q (e z))).val)),
        rz.classOf = z.val ∧ rz.val.domain.curve.nodes = ∅ ∧ rz.val.param = triv.κ_Q (e z) ∧
        ∀ c, rz.val.u c = triv.U_Q (e z, (triv.Q.realise (triv.a_Q (e z)) (hz_iso.hom c)).val) := by
    intro z hz
    obtain ⟨rz, hz_iso, hcl, hnd, hpa, hu⟩ :=
      triv.rep_on (e z) (triv.img_sub_O_Q ⟨z, hU_sub_triv hz, rfl⟩)
    refine ⟨rz, hz_iso, ?_, hnd, hpa, hu⟩
    rw [hcl, e.left_inv hz.1]
  let repData (z : ↥(locus J β α)) :
      { rz : StableThickened J β α //
        (z = x → rz = triv.r₀) ∧
        (z ∉ U → rz = triv.r₀) ∧
        ∀ _hz : z ∈ U,
          ∃ (hz_iso : MarkedCurve.Iso rz.val.domain
            (dropAux (n := n) (r := 3) (triv.Q.obj (triv.a_Q (e z))).val)),
            rz.classOf = z.val ∧ rz.val.domain.curve.nodes = ∅ ∧ rz.val.param = triv.κ_Q (e z) ∧
            ∀ c, rz.val.u c =
              triv.U_Q (e z, (triv.Q.realise (triv.a_Q (e z)) (hz_iso.hom c)).val) } :=
    if hz : z ∈ U then
      if hzx : z = x then
        ⟨triv.r₀, fun _ => rfl, fun hnu => absurd hz hnu, fun _ => by
          subst hzx
          exact ⟨triv.iso₀, triv.r₀_class, triv.r₀_smooth, triv.r₀_param, triv.r₀_u⟩⟩
      else
        ⟨(hrep_spec z hz).choose, fun h => absurd h hzx, fun hnu => absurd hz hnu,
          fun _ => (hrep_spec z hz).choose_spec⟩
    else
      ⟨triv.r₀, fun _ => rfl, fun _ => rfl, fun h => absurd h hz⟩
  let r : ↥(locus J β α) → StableThickened J β α := fun z => (repData z).1
  have hr₀ : r x = triv.r₀ := (repData x).2.1 rfl
  have hr_out : ∀ z, z ∉ U → r z = triv.r₀ := fun z hz => (repData z).2.2.1 hz
  let iso : ∀ z, z ∈ U →
      MarkedCurve.Iso (r z).val.domain
        (dropAux (n := n) (r := 3) (triv.Q.obj (triv.a_Q (e z))).val) :=
    fun z hz => ((repData z).2.2.2 hz).choose
  have hclass : ∀ z ∈ U, (r z).classOf = z.val :=
    fun z hz => ((repData z).2.2.2 hz).choose_spec.1
  have hnodes : ∀ z ∈ U, (r z).val.domain.curve.nodes = ∅ :=
    fun z hz => ((repData z).2.2.2 hz).choose_spec.2.1
  have hparam : ∀ z ∈ U, (r z).val.param = triv.κ_Q (e z) :=
    fun z hz => ((repData z).2.2.2 hz).choose_spec.2.2.1
  have hu : ∀ z (hz : z ∈ U) (c : (r z).val.domain.curve.C),
      (r z).val.u c =
        triv.U_Q (e z, (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val) :=
    fun z hz => ((repData z).2.2.2 hz).choose_spec.2.2.2
  -- Step 7: Verify h_JΩ and h_JΩ_symm via surjectivity of fd.triv on the fibre over a_Q (e z).
  have h_JΩ_both : ∀ z (hz : z ∈ U) (c : (r z).val.domain.curve.C),
      ((r z).val.u c,
        triv.r₀.val.u (triv.r₀.val.domain.curve.ν
          (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val))) ∈ jt.Ω ∧
      (triv.r₀.val.u (triv.r₀.val.domain.curve.ν
          (triv.π_N (triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)).val)),
        (r z).val.u c) ∈ jt.Ω := by
    intro z hz c
    let qc : triv.Q.F.fibre (triv.a_Q (e z)) :=
      triv.Q.realise (triv.a_Q (e z)) ((iso z hz).hom c)
    obtain ⟨p, hp⟩ := (fd.triv_bij (triv.a_Q (e z)) (fd.img_sub_V_B z (hU_sub_fd hz))).2 qc
    have hq_eq : q (z, p) = qc.val := congrArg Subtype.val hp
    have hu_eq : (r z).val.u c = u₁ (z, p) := by
      rw [hu z hz c]
      change triv.U_Q (e z, qc.val) = triv.U_Q (e z, q (z, p))
      rw [hq_eq]
    have hu₂_eq : triv.r₀.val.u (triv.r₀.val.domain.curve.ν (triv.π_N qc.val)) = u₂ (z, p) := by
      change _ = triv.r₀.val.u (triv.r₀.val.domain.curve.ν (triv.π_N (q (z, p))))
      rw [hq_eq]
    rw [hu_eq, hu₂_eq]
    exact hU_open_Ω z (hU_sub_U_open hz) p
  exact ⟨{
    U := U
    U_nhds := hU_nhds
    U_path := hU_path
    U_sub := hU_sub_triv
    r := r
    hclass := hclass
    hnodes := hnodes
    hr₀ := hr₀
    hr_out := hr_out
    iso := iso
    hparam := hparam
    hu := hu
    h_JΩ := fun z hz c => (h_JΩ_both z hz c).1
    h_JΩ_symm := fun z hz c => (h_JΩ_both z hz c).2
  }⟩

theorem proved : LocalBanachSliceStage := by
  unfold LocalBanachSliceStage Statement AtRegular
  dsimp only
  intro E X _ _ _ _ M atlas J β D g n hDM hHol Idx _ data
    hCharts hInc hGlue c hC1 τ hTop hT2 A hOpen hLoc hEucl e x jt triv hx
  obtain ⟨fd⟩ := ImplicitAtlas.Impl.Full.GW.EquivariantLocalStageParts.BanachTrivFibre.Main.proved
    M atlas J β D g n hDM hHol Idx data hCharts hInc hGlue c hC1 τ hTop hT2 A hOpen hLoc hEucl
    e x hx triv
  exact build_fixedOrderSliceFamily jt triv fd

end ImplicitAtlas.Full.GW.SmoothOrient.IndexFrame.GeometryLocalAnchor.Banach.Core.Slice.Main
end
