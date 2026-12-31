import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Hausdorff
import ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid
import ImplicitAtlas.Impl.Full.GW.DMClassify.Basic
import ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies.ChangeLabels
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab.StableRange

/-!
# Continuity of the Forward Map into the Gromov Topology (`B = ∅`)

At each `z₀ ∈ U`, rigidifies `solDomain S z₀` by `ρ : DM.Rigidification`, lifts the `ρ.ℓ`
smooth points locally to continuous sections on `S.P` via `Move.get_disc`, applies
`Move.change_labels` to obtain a continuous holomorphic classification into a curve patch `R`
of type `(g, n + ρ.ℓ)`, and composes with `R.total` (continuous by `DMClassify.Basic.proved`)
to show Hausdorff convergence of graphs into `forgottenBall D m₀ ρ ε`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Stab

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

set_option maxHeartbeats 1600000

section EmptyContinuity

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {D : GraphMetrics X}
  {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}
  {a : StableThickened J β α} (S : Slice a.val)

/-- Local continuity of the empty-family forward map into `τ` satisfying `PresentsGromov`. -/
theorem continuousOn_empty_fwd (hD : D.DMCompatible) (hAss : S.Assembled)
    (hP : WT.HolomorphicPatch S.P)
    {τ : TopologicalSpace (ThickenedMapSpace J β α)}
    (hGromov : PresentsGromov D J β g n
      (TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ))
    {U : Set S.Solutions} (hU_open : IsOpen U)
    (hstab : ∀ z ∈ U, mapStable (solDomain S z).curve.analyticAut (solDomain S z).mark (solMap S z))
    (fwd : S.Solutions → ThickenedMapSpace J β α)
    (hfwd_eq : ∀ z (hz : z ∈ U), fwd z = (buildEmpty S hAss z (hstab z hz)).classOf) :
    @ContinuousOn _ _ _ τ fwd U := by
  classical
  letI : TopologicalSpace (ThickenedMapSpace J β α) := τ
  letI : TopologicalSpace (StableMapSpace J β g n) :=
    TopologicalSpace.coinduced (emptyEquiv (J := J) (β := β) (α := α)) τ
  have hcont_symm : Continuous (emptyEquiv (J := J) (β := β) (α := α)).symm := by
    refine continuous_def.mpr fun W hW => ?_
    change @IsOpen _ τ ((emptyEquiv (J := J) (β := β) (α := α)) ⁻¹'
      ((emptyEquiv (J := J) (β := β) (α := α)).symm ⁻¹' W))
    have hpre : (emptyEquiv (J := J) (β := β) (α := α)) ⁻¹'
        ((emptyEquiv (J := J) (β := β) (α := α)).symm ⁻¹' W) = W := by
      ext x; simp
    rw [hpre]; exact hW
  have hcomp_eq : fwd = (emptyEquiv (J := J) (β := β) (α := α)).symm ∘
      (emptyEquiv (J := J) (β := β) (α := α) ∘ fwd) := by
    funext z; simp
  rw [hcomp_eq]
  refine hcont_symm.continuousOn.comp ?_ (Set.mapsTo_univ _ _)
  let gmap : S.Solutions → StableMapSpace J β g n :=
    emptyEquiv (J := J) (β := β) (α := α) ∘ fwd
  have hgmap_eq : ∀ z (hz : z ∈ U), gmap z = (buildStableMap S hAss z (hstab z hz)).classOf := by
    intro z hz
    change emptyEquiv (fwd z) = _
    rw [hfwd_eq z hz]
    exact Quotient.sound (s := stableMapSetoid J β g n) ⟨MarkedCurve.Iso.refl _, fun _ => rfl⟩
  rw [continuousOn_iff_continuous_restrict]
  refine continuous_iff_continuousAt.mpr fun ⟨z₀, hz₀⟩ => ?_
  rw [ContinuousAt]
  intro W hW
  let m₀ := buildStableMap S hAss z₀ (hstab z₀ hz₀)
  have hg₀ : gmap z₀ = m₀.classOf := hgmap_eq z₀ hz₀
  have hW_int : m₀.classOf ∈ interior W := hg₀ ▸ mem_interior_iff_mem_nhds.mpr hW
  obtain ⟨ρ⟩ := ImplicitAtlas.Impl.Full.GW.GromovBasisLaws.Rigid.proved M D hD J β g n m₀
  obtain ⟨ε, hε, hball_sub⟩ := (hGromov m₀ ρ W).mp hW_int
  let r := ρ.ℓ
  have hr_range : stableRange g (n + r) :=
    stableRange_of_isStable (addMarks m₀.domain r ρ.y ρ.hy) ρ.stable
  let y₀ : PatchLabels S.P r := ⟨z₀.val.base, ρ.y⟩
  have hy₀_valid : Label.valid (n := n) (ℓ := S.stab.ℓ) y₀ := ρ.hy
  have hy₀_stab : IsStable (markedRelation g (n + r)) (Label.marked y₀ hy₀_valid) := ρ.stable
  obtain ⟨R, hR, U_Y, c_Y, f_Y, hUY_open, hy₀_UY, _, hfY_cont, hUY_iso⟩ :=
    Move.change_labels S.stab.range_ok hr_range S.P hP y₀ hy₀_valid hy₀_stab
  have hsec_ex : ∀ j : Fin r,
      ∃ (Vj : Set S.P.B) (σj : S.P.B → S.P.T),
        IsOpen Vj ∧ z₀.val.base ∈ Vj ∧ ContinuousOn σj Vj ∧
        σj z₀.val.base = (S.P.realise z₀.val.base (ρ.y j)).val ∧
        ∀ b ∈ Vj, S.P.F.proj (σj b) = b := by
    intro j
    have hj_not_node : ρ.y j ∉ (S.P.obj z₀.val.base).val.curve.nodes := by
      have h := (addMarks m₀.domain r ρ.y ρ.hy).mark_not_mem_nodes (Fin.natAdd n j)
      have hsymm : finSumFinEquiv.symm (Fin.natAdd n j) = Sum.inr j := by
        rw [← finSumFinEquiv_apply_right, Equiv.symm_apply_apply]
      simpa [addMarks, hsymm] using h
    obtain ⟨φ, hφ⟩ := Move.get_disc (S.P.toData hP) z₀.val.base
      (S.P.realise z₀.val.base (ρ.y j)).val (S.P.realise _ _).property
      (smooth_of_not_node S hj_not_node)
    have hnear := Move.ok_near (S.P.toData hP) hφ
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnear
    obtain ⟨pB, hpB, pC, hpC, hok⟩ := hnear
    obtain ⟨Vj, hVj_sub, hVj_open, hz₀_Vj⟩ := mem_nhds_iff.mp hpB
    have h0_mem : pC 0 := mem_of_mem_nhds hpC
    let σj : S.P.B → S.P.T := fun b => Move.point (S.P.toData hP) z₀.val.base φ b 0
    refine ⟨Vj, σj, hVj_open, hz₀_Vj, ?_, Move.at_zero (S.P.toData hP) hφ,
      fun b hb => Move.point_proj (S.P.toData hP) hφ (hok (hVj_sub hb) h0_mem)⟩
    have hch : ContinuousOn (fun b => (chartAt (BaseModel g (n + S.stab.ℓ)) z₀.val.base b, (0 : ℂ))) Vj :=
      ((chartAt (BaseModel g (n + S.stab.ℓ)) z₀.val.base).continuousOn.mono
        fun b hb => (hok (hVj_sub hb) h0_mem).1).prod continuousOn_const
    exact φ.continuousOn_symm.comp hch fun b hb => (hok (hVj_sub hb) h0_mem).2
  choose Vj σj hVj_open hz₀_Vj hσj_cont hσj_at hσj_proj using hsec_ex
  let V_B : Set S.P.B := ⋂ j : Fin r, Vj j
  have hVB_open : IsOpen V_B := isOpen_iInter_of_finite hVj_open
  have hz₀_VB : z₀.val.base ∈ V_B := Set.mem_iInter.mpr hz₀_Vj
  let sec : S.P.B → PatchLabels S.P r := fun b =>
    if hb : b ∈ V_B then
      ⟨b, fun j => (S.P.realise b).symm ⟨σj j b, hσj_proj j b (Set.mem_iInter.mp hb j)⟩⟩
    else y₀
  have hsec_at : sec z₀.val.base = y₀ := by
    simp only [sec, dif_pos hz₀_VB, y₀]
    congr 1; funext j
    exact (S.P.realise z₀.val.base).symm_apply_eq.mpr (Subtype.ext (hσj_at j))
  have hsec_cont : @ContinuousOn _ _ _ (Label.labelTop S.P r) sec V_B := by
    letI := Label.labelTop S.P r
    rw [continuousOn_iff_continuous_restrict]
    have hcomp_fun : (fun y : PatchLabels S.P r => (y.1, fun j => (S.P.realise y.1 (y.2 j)).val)) ∘
        V_B.restrict sec = fun b : V_B => (b.1, fun j => σj j b.1) := by
      funext ⟨b, hb⟩
      ext
      · simp [sec, dif_pos hb]
      · simp [sec, dif_pos hb, Homeomorph.apply_symm_apply]
    rw [continuous_induced_rng, hcomp_fun]
    exact continuous_subtype_val.prod_mk (continuous_pi fun j =>
      (hσj_cont j).restrict.comp (Continuous.subtype_mk continuous_subtype_val
        fun b => Set.mem_iInter.mp b.2 j))
  have hUY_nhds : sec ⁻¹' U_Y ∈ 𝓝 z₀.val.base := by
    letI := Label.labelTop S.P r
    exact (hsec_cont.continuousAt (hVB_open.mem_nhds hz₀_VB)) (hUY_open.mem_nhds (hsec_at.symm ▸ hy₀_UY))
  obtain ⟨V'_B, hV'B_sub, hV'B_open, hz₀_V'B⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hVB_open.mem_nhds hz₀_VB) hUY_nhds)
  have hR_cont : letI := D.curves.points g (n + r); Continuous R.total :=
    ((ImplicitAtlas.Impl.Full.GW.DMClassify.Basic.proved D hD).1 g (n + r) R hR).2
  let Ψ : S.P.T → PointedClasses g (n + r) := fun p => R.total (f_Y (sec (S.P.F.proj p), p))
  let Φ : S.P.T × X → X × PointedClasses g (n + r) := fun q => (q.2, Ψ q.1)
  have hΦ_cont : @ContinuousOn _ _ _ (D.product g (n + r)).toUniformSpace.toTopologicalSpace
      Φ ((S.P.F.proj ⁻¹' V'_B) ×ˢ Set.univ) := by
    change @ContinuousOn _ _ _ (graphMetricTopology (D.product g (n + r))) _ _
    rw [D.compatible g (n + r)]
    letI := D.curves.points g (n + r)
    refine continuousOn_snd.prod ?_
    refine hR_cont.comp_continuousOn ?_
    letI : TopologicalSpace (PatchLabels S.P r) := Label.labelTop S.P r
    have hpair_cont : ContinuousOn
        (fun q : S.P.T × X => (sec (S.P.F.proj q.1), q.1))
        ((S.P.F.proj ⁻¹' V'_B) ×ˢ Set.univ) :=
      (hsec_cont.comp (S.P.F.proj_continuous.comp continuous_fst).continuousOn
        fun q hq => (hV'B_sub hq.1).1).prod continuousOn_fst
    refine hfY_cont.comp hpair_cont fun q hq => ?_
    refine ⟨(hV'B_sub hq.1).2, ?_⟩
    change S.P.F.proj q.1 = (sec (S.P.F.proj q.1)).1
    simp only [sec, dif_pos (hV'B_sub hq.1).1]
  let gm := S.input.graphMetric
  letI : MetricSpace (X × PointedClasses g (n + r)) := D.product g (n + r)
  have hG₀_sub : AN.GWTuple.graph z₀.val ⊆ (S.P.F.proj ⁻¹' V'_B) ×ˢ Set.univ := by
    rintro ⟨p, x⟩ ⟨c, hc⟩
    have hp : p = c.1 := (congrArg Prod.fst hc).symm
    refine ⟨?_, Set.mem_univ _⟩
    change S.input.family.proj p ∈ V'_B
    rw [hp, c.2]; exact hz₀_V'B
  have hopen_dom : IsOpen ((S.P.F.proj ⁻¹' V'_B) ×ˢ (Set.univ : Set X)) :=
    (hV'B_open.preimage S.P.F.proj_continuous).prod isOpen_univ
  obtain ⟨δ, hδ0, hδ_bound⟩ := exists_delta_hausdorff_image_lt (gm := gm)
    (graph_isCompact S z₀) hopen_dom hG₀_sub Φ hΦ_cont hε
  let O : Set U :=
    {z | z.1.val.base ∈ V'_B ∧
      @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace
        (AN.GWTuple.graph z.1.val) (AN.GWTuple.graph z₀.val) < δ}
  have hO_open : IsOpen O := by
    have hcb : Continuous (fun z : U => z.1.val.base) :=
      (AN.GWTuple.continuous_base S.input).comp (continuous_subtype_val.comp continuous_subtype_val)
    letI : TopologicalSpace (Set (S.P.T × X)) := gm.hausdorffTopology
    have hcg : Continuous (fun z : U => AN.GWTuple.graph z.1.val) :=
      (AN.GWTuple.continuous_graph S.input).comp (continuous_subtype_val.comp continuous_subtype_val)
    have hball_open : IsOpen (@EMetric.ball _ gm.setPseudoEMetric (AN.GWTuple.graph z₀.val) δ) :=
      @EMetric.isOpen_ball _ gm.setPseudoEMetric _ _
    exact (hV'B_open.preimage hcb).inter (hball_open.preimage hcg)
  have hO_mem : (⟨z₀, hz₀⟩ : U) ∈ O := ⟨hz₀_V'B, by
    change @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace _ _ < δ
    rw [@EMetric.hausdorffEdist_self _ gm.metric.toPseudoEMetricSpace]; exact hδ0⟩
  rw [Filter.mem_map]
  refine Filter.mem_of_superset (hO_open.mem_nhds hO_mem) fun z hz => hball_sub ?_
  let mz := buildStableMap S hAss z.1 (hstab z.1 z.2)
  let yz : PatchLabels S.P r :=
    ⟨z.1.val.base, fun j => (S.P.realise z.1.val.base).symm
      ⟨σj j z.1.val.base, hσj_proj j z.1.val.base (Set.mem_iInter.mp (hV'B_sub hz.1).1 j)⟩⟩
  have hyz_eq : sec z.1.val.base = yz := dif_pos (hV'B_sub hz.1).1
  have hyz_UY : yz ∈ U_Y := hyz_eq ▸ (hV'B_sub hz.1).2
  obtain ⟨hval_z, iz, hiz⟩ := hUY_iso yz hyz_UY
  have hstab_z : IsStable (markedRelation g (n + r)) (addMarks mz.domain r yz.2 hval_z) :=
    (IsStable.congr_iff (markedRelation g (n + r))
      (markedIso_iff_nonemptyIso.mpr ⟨iz⟩)).mpr (R.obj (c_Y yz)).property
  let Lz : ExtraMarks mz r := ⟨yz.2, hval_z, hstab_z⟩
  have himg_eq : ∀ (w : U) (b_c : R.B)
      (Lw : ExtraMarks (buildStableMap S hAss w.1 (hstab w.1 w.2)) r)
      (iw : MarkedCurve.Iso Lw.curve.val (R.obj b_c).val)
      (_ : ∀ x, f_Y (sec w.1.val.base, (S.P.realise w.1.val.base x).val) =
        (R.realise b_c (iw.hom x)).val),
      Φ '' AN.GWTuple.graph w.1.val = Lw.image := by
    intro w b_c Lw iw hiw
    ext p
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      let x := (S.P.realise w.1.val.base).symm c
      refine ⟨x, ?_⟩
      have hcx : (S.P.realise w.1.val.base x).val = c.1 := by simp [x]
      have hproj : S.P.F.proj c.1 = w.1.val.base := c.2
      refine Prod.ext (by simp [buildStableMap, solMap, x, Φ]) ?_
      change intoUniversal Lw.curve x = R.total (f_Y (sec (S.P.F.proj c.1), c.1))
      rw [hproj, ← hcx, hiw x, total_realise_eq]
      exact Quotient.sound ⟨iw.hom, ⟨iw, rfl⟩, iw.hom_mark, rfl⟩
    · rintro ⟨x, rfl⟩
      refine ⟨((S.P.realise w.1.val.base x).1, w.1.val.map (S.P.realise w.1.val.base x)),
        ⟨S.P.realise w.1.val.base x, rfl⟩, ?_⟩
      refine Prod.ext rfl ?_
      change R.total (f_Y (sec (S.P.F.proj (S.P.realise w.1.val.base x).1),
        (S.P.realise w.1.val.base x).1)) = intoUniversal Lw.curve x
      rw [(S.P.realise w.1.val.base x).property, hiw x, total_realise_eq]
      symm
      exact Quotient.sound ⟨iw.hom, ⟨iw, rfl⟩, iw.hom_mark, rfl⟩
  have hLz_img : Φ '' AN.GWTuple.graph z.1.val = Lz.image :=
    himg_eq z (c_Y yz) Lz iz fun x => by rw [hyz_eq]; exact hiz x
  obtain ⟨_, iz₀, hiz₀⟩ := hUY_iso y₀ hy₀_UY
  have hL₀_img : Φ '' AN.GWTuple.graph z₀.val = (rigidCentre m₀ ρ).image :=
    himg_eq ⟨z₀, hz₀⟩ (c_Y y₀) (rigidCentre m₀ ρ) iz₀ fun x => by rw [hsec_at]; exact hiz₀ x
  refine ⟨mz, (hgmap_eq z.1 z.2).symm, Lz, (ExtraMarks.close_iff D hD.2 Lz (rigidCentre m₀ ρ) ε).mpr ?_⟩
  rw [← hLz_img, ← hL₀_img]
  have hne1 : (AN.GWTuple.graph z.1.val).Nonempty := by
    obtain ⟨p, hp⟩ := Lz.image_nonempty
    rw [← hLz_img] at hp
    exact ⟨hp.choose, hp.choose_spec.1⟩
  have hne2 : (AN.GWTuple.graph z₀.val).Nonempty := by
    obtain ⟨p, hp⟩ := (rigidCentre m₀ ρ).image_nonempty
    rw [← hL₀_img] at hp
    exact ⟨hp.choose, hp.choose_spec.1⟩
  exact hδ_bound (AN.GWTuple.graph z.1.val) hne1 hne2 hz.2

end EmptyContinuity

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
