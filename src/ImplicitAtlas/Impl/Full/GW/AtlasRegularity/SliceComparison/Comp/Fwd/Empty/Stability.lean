import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty.Disc
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.Stability
import ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.Stability
import ImplicitAtlas.Impl.Full.DM.StableComponents.Basic

/-!
# Open Stability Neighborhood Near the Slice Center (`B = ∅`)

Using local smooth fibre discs around each auxiliary mark of `S.P` (`Disc.lean`), transversality
of `S.stab.D` at `S.center`, and compactness of `S.stab.D.carrier`, constructs an open
neighborhood `U` of `⟨S.center, h⟩` in `S.Solutions` on which `solMap S z` is non-constant
on every unstable component and hence `mapStable`.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter TopologicalSpace
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical ImplicitAtlas.Full.DM
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty

set_option maxHeartbeats 1600000

section EmptyStability

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X} {g n : ℕ}
  {ι : Type} [Fintype ι] [IsEmpty ι] {α : ι → ThickeningDatum g n atlas J}
  {a : StableThickened J β α} (S : Slice a.val)

private lemma exists_open_avoids_divisor (h : S.center.IsModuliPoint S.input)
    {V_B : Set S.P.B} (hVB : IsOpen V_B) (hsV : S.s ∈ V_B)
    (q₁ : S.P.B → S.P.T) (hq₁_cont : ContinuousAt q₁ S.s)
    (hq₁_proj : ∀ b ∈ V_B, S.P.F.proj (q₁ b) = b)
    (havoid : S.center.map ⟨q₁ S.s, hq₁_proj S.s hsV⟩ ∉ S.stab.D.carrier) :
    ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
      ∀ z ∈ U, ∃ hb : z.val.base ∈ V_B,
        z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hb⟩ ∉ S.stab.D.carrier := by
  let gm := S.input.graphMetric
  letI : T2Space S.P.T := S.P.geom.total_hausdorff
  letI : T2Space X := M.hausdorff
  have hG_closed : IsClosed (AN.GWTuple.graph S.center) := (graph_isCompact S ⟨S.center, h⟩).isClosed
  have hdisj : ∀ x ∈ S.stab.D.carrier, (q₁ S.s, x) ∉ AN.GWTuple.graph S.center := by
    intro x hx ⟨c, hc⟩
    have hceq : c = ⟨q₁ S.s, hq₁_proj S.s hsV⟩ := Subtype.ext (congrArg Prod.fst hc)
    have hc2 : S.center.map c = x := congrArg Prod.snd hc
    rw [hceq] at hc2
    exact havoid (hc2.symm ▸ hx)
  have hball_ex : ∀ x ∈ S.stab.D.carrier,
      ∃ rx : ENNReal, 0 < rx ∧
        Disjoint (@EMetric.ball _ gm.metric.toPseudoEMetricSpace (q₁ S.s, x) (rx + rx))
          (AN.GWTuple.graph S.center) := by
    intro x hx
    have hopen : @IsOpen _ gm.metric.toUniformSpace.toTopologicalSpace
        (AN.GWTuple.graph S.center)ᶜ := by
      rw [gm.compatible]; exact hG_closed.isOpen_compl
    obtain ⟨ε, hε0, hsub⟩ := @EMetric.isOpen_iff _ gm.metric.toPseudoEMetricSpace
      (AN.GWTuple.graph S.center)ᶜ |>.mp hopen (q₁ S.s, x) (hdisj x hx)
    let rx : ENNReal := min (ε / 2) 1
    refine ⟨rx, lt_min (ENNReal.half_pos hε0.ne') zero_lt_one, Set.disjoint_left.mpr fun p hp hpG => ?_⟩
    have h2 : rx + rx ≤ ε := (add_le_add (min_le_left _ _) (min_le_left _ _)).trans_eq (ENNReal.add_halves ε)
    exact hsub (lt_of_lt_of_le hp h2) hpG
  choose rx hrx0 hrx_disj using hball_ex
  have hD_comp : IsCompact (({q₁ S.s} : Set S.P.T) ×ˢ S.stab.D.carrier) :=
    isCompact_singleton.prod S.stab.D.compact
  have hcov : ({q₁ S.s} : Set S.P.T) ×ˢ S.stab.D.carrier ⊆
      ⋃ x : S.stab.D.carrier,
        @EMetric.ball _ gm.metric.toPseudoEMetricSpace (q₁ S.s, x.1) (rx x.1 x.2) := by
    rintro ⟨p, x⟩ ⟨hp, hx⟩
    rw [Set.mem_singleton_iff] at hp; subst hp
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, @EMetric.mem_ball_self _ gm.metric.toPseudoEMetricSpace _ _ (hrx0 x hx)⟩
  have hopen_cov : ∀ x : S.stab.D.carrier,
      IsOpen (@EMetric.ball _ gm.metric.toPseudoEMetricSpace (q₁ S.s, x.1) (rx x.1 x.2)) := fun x => by
    have h := @EMetric.isOpen_ball _ gm.metric.toPseudoEMetricSpace (q₁ S.s, x.1) (rx x.1 x.2)
    rwa [gm.compatible] at h
  obtain ⟨F, hF⟩ := hD_comp.elim_finite_subcover _ hopen_cov hcov
  let W : Set (S.P.T × X) :=
    ⋃ x ∈ F, @EMetric.ball _ gm.metric.toPseudoEMetricSpace (q₁ S.s, x.1) (rx x.1 x.2)
  obtain ⟨V_T, _, hVT_open, _, hq₁_VT, hD_sub, hprod_sub⟩ :=
    generalized_tube_lemma isCompact_singleton S.stab.D.compact (isOpen_biUnion fun x _ => hopen_cov x) hF
  let δ : ENNReal := min (F.inf (fun x => rx x.1 x.2)) 1
  have hδ0 : 0 < δ :=
    lt_min ((Finset.lt_inf_iff (by simp : (0 : ENNReal) < ⊤)).mpr fun x _ => hrx0 x.1 x.2)
      zero_lt_one
  obtain ⟨V'_B, hV'B_sub, hV'B_open, hsV'⟩ :=
    mem_nhds_iff.mp (Filter.inter_mem (hVB.mem_nhds hsV) (hq₁_cont (hVT_open.mem_nhds (hq₁_VT rfl))))
  let U : Set S.Solutions :=
    {z | z.val.base ∈ V'_B ∧
      @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace
        (AN.GWTuple.graph z.val) (AN.GWTuple.graph S.center) < δ}
  have hU_open : IsOpen U := by
    have hcont_b : Continuous (fun z : S.Solutions => z.val.base) :=
      (AN.GWTuple.continuous_base S.input).comp continuous_subtype_val
    letI : TopologicalSpace (Set (S.P.T × X)) := gm.hausdorffTopology
    have hcont_g : Continuous (fun z : S.Solutions => AN.GWTuple.graph z.val) :=
      (AN.GWTuple.continuous_graph S.input).comp continuous_subtype_val
    have hball_open : IsOpen (@EMetric.ball _ gm.setPseudoEMetric (AN.GWTuple.graph S.center) δ) :=
      @EMetric.isOpen_ball _ gm.setPseudoEMetric _ _
    exact (hV'B_open.preimage hcont_b).inter (hball_open.preimage hcont_g)
  refine ⟨U, hU_open, ⟨hsV', by
    change @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace _ _ < δ
    rw [@EMetric.hausdorffEdist_self _ gm.metric.toPseudoEMetricSpace]; exact hδ0⟩, fun z hz => ?_⟩
  have hbV : z.val.base ∈ V_B := (hV'B_sub hz.1).1
  refine ⟨hbV, fun hmemD => ?_⟩
  letI : PseudoEMetricSpace (S.P.T × X) := gm.metric.toPseudoEMetricSpace
  have hpair_in_W : (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) ∈ W :=
    hprod_sub ⟨(hV'B_sub hz.1).2, hD_sub hmemD⟩
  obtain ⟨x, hxF, hxball⟩ := Set.mem_iUnion₂.mp hpair_in_W
  have hmem_gz : (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) ∈
      AN.GWTuple.graph z.val := ⟨⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩, rfl⟩
  have hinf_lt : EMetric.infEdist
      (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩)
      (AN.GWTuple.graph S.center) < δ :=
    lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hmem_gz) hz.2
  obtain ⟨g0, hg0_mem, hg0_dist⟩ := EMetric.infEdist_lt_iff.mp hinf_lt
  have hδ_le : δ ≤ rx x.1 x.2 := (min_le_left _ _).trans (Finset.inf_le hxF)
  have htri : edist g0 (q₁ S.s, x.1) < rx x.1 x.2 + rx x.1 x.2 := by
    calc edist g0 (q₁ S.s, x.1)
        ≤ edist g0 (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) +
          edist (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) (q₁ S.s, x.1) :=
          edist_triangle _ _ _
      _ = edist (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) g0 +
          edist (q₁ z.val.base, z.val.map ⟨q₁ z.val.base, hq₁_proj z.val.base hbV⟩) (q₁ S.s, x.1) := by
          rw [edist_comm]
      _ < δ + rx x.1 x.2 := ENNReal.add_lt_add hg0_dist hxball
      _ ≤ rx x.1 x.2 + rx x.1 x.2 := add_le_add_right hδ_le _
  exact Set.disjoint_left.mp (hrx_disj x.1 x.2) htri hg0_mem

private lemma isStable_dropAux_of_zero {g n ℓ : ℕ} (hℓ : ℓ = 0)
    (C : MarkedCurve g (n + ℓ)) (hC : IsStable (markedRelation g (n + ℓ)) C) :
    IsStable (markedRelation g n) (dropAux C) := by
  subst hℓ
  have hiso : MarkedCurve.Iso (dropAux C) C :=
    { lift := Diffeomorph.refl 𝓘(ℂ, ℂ) C.curve.N ω
      hom := Equiv.refl C.curve.C
      hom_ν := fun _ => rfl
      hom_mark := fun _ => rfl }
  exact (DM.IsStable.congr_iff _ (markedIso_iff_nonemptyIso.mpr ⟨hiso⟩)).mpr hC

/-- Open neighborhood of `⟨S.center, h⟩` in `S.Solutions` on which every `solMap S z` is stable. -/
theorem exists_open_stable (hAss : S.Assembled) (hP : WT.HolomorphicPatch S.P)
    (h : S.center.IsModuliPoint S.input) :
    ∃ U : Set S.Solutions, IsOpen U ∧ (⟨S.center, h⟩ : S.Solutions) ∈ U ∧
      ∀ z ∈ U, mapStable (solDomain S z).curve.analyticAut (solDomain S z).mark (solMap S z) := by
  by_cases hℓ : S.stab.ℓ = 0
  · refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun z _ => ?_⟩
    rw [mapStable_iff_DM]
    exact DM.IsStableMap.of_isStable _ _ _
      (isStable_dropAux_of_zero hℓ (S.P.obj z.val.base).val (S.P.obj z.val.base).property)
  · have hℓ_pos : 0 < S.stab.ℓ := Nat.pos_of_ne_zero hℓ
    have hper : ∀ i : Fin S.stab.ℓ,
        ∃ Ui : Set S.Solutions, IsOpen Ui ∧ (⟨S.center, h⟩ : S.Solutions) ∈ Ui ∧
          ∀ z ∈ Ui, ∀ p₀ : (solDomain S z).curve.N,
            (solDomain S z).curve.ν p₀ = (S.P.obj z.val.base).val.mark (Fin.natAdd n i) →
            ∃ p₁ : (solDomain S z).curve.N,
              ConnectedComponents.mk p₁ = ConnectedComponents.mk p₀ ∧
              solMap S z ((solDomain S z).curve.ν p₁) ≠ solMap S z ((solDomain S z).curve.ν p₀) := by
      intro i
      obtain ⟨φ, hφ⟩ := Move.get_disc (S.P.toData hP) S.s (S.P.F.mark (Fin.natAdd n i) S.s)
        (S.P.F.mark_section _ _) (S.P.geom.marked_smooth _ _)
      have hnear := (Move.ok_near (S.P.toData hP) hφ).and
        ((Move.point_cont (S.P.toData hP) hφ)
          (S.P.geom.open_smooth.mem_nhds (S.P.geom.marked_smooth _ _)))
      rw [nhds_prod_eq, Filter.eventually_prod_iff] at hnear
      obtain ⟨pB, hpB, pC, hpC, hok_sm⟩ := hnear
      obtain ⟨V_B, hVB_sub, hVB_open, hsV⟩ := mem_nhds_iff.mp hpB
      obtain ⟨r, hr, hball_sub⟩ := Metric.mem_nhds_iff.mp hpC
      have hok_s : ∀ w ∈ Metric.ball (0 : ℂ) r, Move.ok (S.P.toData hP) S.s φ S.s w :=
        fun w hw => (hok_sm (hVB_sub hsV) (hball_sub hw)).1
      obtain ⟨w₁, hw₁, havoid⟩ := exists_disc_point_outside_divisor S hP i hφ hr hok_s
      let q₁ : S.P.B → S.P.T := fun b => Move.point (S.P.toData hP) S.s φ b w₁
      have hq₁_proj : ∀ b ∈ V_B, S.P.F.proj (q₁ b) = b := fun b hb =>
        Move.point_proj (S.P.toData hP) hφ (hok_sm (hVB_sub hb) (hball_sub hw₁)).1
      have hq₁_cont : ContinuousAt q₁ S.s := by
        have hpair : ContinuousAt (fun b => (chartAt (BaseModel g (n + S.stab.ℓ)) S.s b, w₁)) S.s := by
          rw [ContinuousAt, nhds_prod_eq]
          exact ((chartAt (BaseModel g (n + S.stab.ℓ)) S.s).continuousAt
            (mem_chart_source _ S.s)).prod_mk continuousAt_const
        exact ContinuousAt.comp (g := φ.symm)
          (f := fun b => (chartAt (BaseModel g (n + S.stab.ℓ)) S.s b, w₁))
          (φ.continuousAt_symm (hok_s w₁ hw₁).2) hpair
      have hmk_near : ∀ᶠ b in 𝓝 S.s,
          S.P.F.mark (Fin.natAdd n i) b ∈ φ.source ∧
          (φ (S.P.F.mark (Fin.natAdd n i) b)).2 ∈ Metric.ball (0 : ℂ) r := by
        have hmc : ContinuousAt (S.P.F.mark (Fin.natAdd n i)) S.s :=
          (S.P.F.mark_continuous _).continuousAt
        have hφc : ContinuousAt (fun t => (φ t).2) (S.P.F.mark (Fin.natAdd n i) S.s) :=
          continuous_snd.continuousAt.comp (φ.continuousAt hφ.1)
        have hval0 : (φ (S.P.F.mark (Fin.natAdd n i) S.s)).2 = 0 := by rw [hφ.2.1]
        exact Filter.inter_mem (hmc (φ.open_source.mem_nhds hφ.1))
          ((hφc.comp hmc) (Metric.isOpen_ball.mem_nhds (hval0.symm ▸ Metric.mem_ball_self hr)))
      obtain ⟨V'_B, hV'B_sub, hV'B_open, hsV'⟩ :=
        mem_nhds_iff.mp (Filter.inter_mem (hVB_open.mem_nhds hsV) hmk_near)
      have hq₁_proj' : ∀ b ∈ V'_B, S.P.F.proj (q₁ b) = b := fun b hb => hq₁_proj b (hV'B_sub hb).1
      obtain ⟨Ui, hUi_open, hUi_mem, hUi_av⟩ :=
        exists_open_avoids_divisor S h hV'B_open hsV' q₁ hq₁_cont hq₁_proj' havoid
      refine ⟨Ui, hUi_open, hUi_mem, fun z hz p₀ hp₀ => ?_⟩
      obtain ⟨hbV', hz_av⟩ := hUi_av z hz
      obtain ⟨hbV, hmk_src, hmk_ball⟩ := hV'B_sub hbV'
      let c₁ : (S.P.obj z.val.base).val.curve.C :=
        (S.P.realise z.val.base).symm ⟨q₁ z.val.base, hq₁_proj' z.val.base hbV'⟩
      obtain ⟨p₁, hp₁⟩ := (S.P.obj z.val.base).val.curve.ν_surjective c₁
      have hp₀' : (S.P.obj z.val.base).val.curve.ν p₀ =
          (S.P.obj z.val.base).val.mark (Fin.natAdd n i) := hp₀
      have hp₀_val : (S.P.realise z.val.base ((S.P.obj z.val.base).val.curve.ν p₀)).val =
          Move.point (S.P.toData hP) S.s φ z.val.base (φ (S.P.F.mark (Fin.natAdd n i) z.val.base)).2 := by
        have h1 : (S.P.realise z.val.base ((S.P.obj z.val.base).val.curve.ν p₀)).val =
            S.P.F.mark (Fin.natAdd n i) z.val.base := by rw [hp₀', S.P.mark]
        rw [h1]
        have hat := Move.at_source (S.P.toData hP) hφ hmk_src
        change Move.point (S.P.toData hP) S.s φ
          (S.P.F.proj (S.P.F.mark (Fin.natAdd n i) z.val.base)) _ = _ at hat
        rw [S.P.F.mark_section] at hat
        exact hat.symm
      have hp₁_val : (S.P.realise z.val.base ((S.P.obj z.val.base).val.curve.ν p₁)).val =
          Move.point (S.P.toData hP) S.s φ z.val.base w₁ := by rw [hp₁]; simp [c₁, q₁]
      have hcomp := same_component_of_smooth_ball S hP hφ hr
        (fun w hw => (hok_sm (hVB_sub hbV) (hball_sub hw)).1)
        (fun w hw => (hok_sm (hVB_sub hbV) (hball_sub hw)).2)
        hmk_ball hw₁ hp₀_val hp₁_val
      refine ⟨p₁, hcomp.symm, fun heq => ?_⟩
      have hval1 : solMap S z ((solDomain S z).curve.ν p₁) =
          z.val.map ⟨q₁ z.val.base, hq₁_proj' z.val.base hbV'⟩ := by
        unfold solMap solDomain dropAux; dsimp only; rw [hp₁]; simp [c₁]
      have hval0 : solMap S z ((solDomain S z).curve.ν p₀) ∈ S.stab.D.interior := by
        obtain ⟨_, _, _, hmarks, _, _, _⟩ := z.property
        have hsub : S.P.realise z.val.base ((solDomain S z).curve.ν p₀) =
            ⟨S.P.F.mark (Fin.natAdd n i) z.val.base, S.P.F.mark_section _ _⟩ :=
          Subtype.ext (by rw [hp₀, S.P.mark])
        unfold solMap; rw [hsub]; exact hmarks i
      rw [hval1] at heq
      exact hz_av (heq.symm ▸ hval0.1)
    choose Ui hUi_open hUi_mem hUi_nc using hper
    refine ⟨⋂ i : Fin S.stab.ℓ, Ui i, isOpen_iInter_of_finite hUi_open,
      Set.mem_iInter.mpr hUi_mem, fun z hz => ?_⟩
    refine ImplicitAtlas.Impl.Full.GW.GromovBubbling.AssemblyContract.mapStable_of_noConst_hol
      J (solDomain S z) (solMap_holomorphic S hAss z) fun K hK => ?_
    have hno_unst : ¬ unstableRational (S.P.obj z.val.base).val K :=
      ImplicitAtlas.Full.DM.Impl.StableComponents.noUnstableRational_of_isStable
        g (n + S.stab.ℓ) (S.P.obj z.val.base).val (S.P.obj z.val.base).property K
    have hcond : 2 < 2 * (S.P.obj z.val.base).val.curve.componentGenus K +
        (specialOn (S.P.obj z.val.base).val K).ncard :=
      ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.component_condition
        (S.P.obj z.val.base).val (Nat.add_pos_right n hℓ_pos) K hno_unst
    have hnot_sub : ¬ specialOn (S.P.obj z.val.base).val K ⊆ specialOn (solDomain S z) K := by
      intro hsub
      have hfin' := ImplicitAtlas.Impl.Full.GW.GromovBubbling.Marks.specialOn_finite (solDomain S z) K
      have hle' := Set.ncard_le_ncard hsub hfin'
      change 2 * (S.P.obj z.val.base).val.curve.componentGenus K +
        (specialOn (solDomain S z) K).ncard ≤ 2 at hK
      omega
    obtain ⟨p₀, ⟨hp₀_K, hp₀_spec⟩, hp₀_not⟩ := Set.not_subset.mp hnot_sub
    have hp₀_mark : ∃ i : Fin S.stab.ℓ,
        (S.P.obj z.val.base).val.curve.ν p₀ = (S.P.obj z.val.base).val.mark (Fin.natAdd n i) := by
      rcases hp₀_spec with hnode | ⟨k, hk⟩
      · exact (hp₀_not ⟨hp₀_K, Or.inl hnode⟩).elim
      · revert hk
        refine Fin.addCases (fun j hk => (hp₀_not ⟨hp₀_K, Or.inr ⟨j, hk⟩⟩).elim)
          (fun i hk => ⟨i, hk.symm⟩) k
    obtain ⟨i, hi⟩ := hp₀_mark
    obtain ⟨p₁, hp₁_K, hne⟩ := hUi_nc i z (Set.mem_iInter.mp hz i) p₀ hi
    exact ⟨p₁, p₀, hp₁_K.trans hp₀_K, hp₀_K, hne⟩

end EmptyStability

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Empty
