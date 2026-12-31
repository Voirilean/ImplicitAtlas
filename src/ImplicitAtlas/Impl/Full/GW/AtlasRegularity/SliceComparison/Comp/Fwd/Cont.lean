import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd.Build

/-!
# Continuity of the forward slice map (nonempty index family)

Proves a parameterized Hausdorff-image continuity lemma on a fibre-product domain and
applies it to show `ContinuousOn fwd U` under `thickenedTopology gm`.
-/

noncomputable section
open scoped Manifold ContDiff ENNReal Topology

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd

open ImplicitAtlas.Full
open ImplicitAtlas.Full.GW
open ImplicitAtlas.Full.GW.Vertical
open DM Filter Set

section ParamHausdorff

/-- A jointly continuous map on a subset `D ⊆ P × Y` induces a map `(p, A) ↦ F(p, ·) '' A`
that is continuous at `(p₀, K)` (with `K` compact) along sets `A` whose fibre `{p} × A ⊆ D`. -/
theorem hausdorffEdist_param_image_lt {P Y Z : Type*} [TopologicalSpace P]
    [MetricSpace Y] [MetricSpace Z] {D : Set (P × Y)} {F : P × Y → Z}
    (hF : ContinuousOn F D) {p₀ : P} {K : Set Y} (hK : IsCompact K)
    (hKD : ∀ y ∈ K, (p₀, y) ∈ D) {ε : ENNReal} (hε : 0 < ε) :
    ∃ V : Set P, IsOpen V ∧ p₀ ∈ V ∧ ∃ δ : ENNReal, 0 < δ ∧
      ∀ p ∈ V, ∀ A : Set Y, (∀ y ∈ A, (p, y) ∈ D) →
        EMetric.hausdorffEdist A K < δ →
        EMetric.hausdorffEdist ((fun y => F (p, y)) '' A) ((fun y => F (p₀, y)) '' K) < ε := by
  by_cases hKne : K.Nonempty
  · let r : ENNReal := min (ε / 2 / 2) 1
    have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
    have hr : 0 < r := lt_min (ENNReal.div_pos hε2.ne' (by simp)) zero_lt_one
    have hr2_lt : r + r < ε := by
      by_cases htop : ε = ⊤
      · subst htop
        exact (add_le_add (min_le_right _ _) (min_le_right _ _)).trans_lt (by norm_num)
      · have h1 : r + r ≤ ε / 2 / 2 + ε / 2 / 2 :=
          add_le_add (min_le_left _ _) (min_le_left _ _)
        rw [ENNReal.add_halves] at h1
        exact h1.trans_lt (ENNReal.half_lt_self hε.ne' htop)
    have hloc : ∀ y ∈ K, ∃ Vy : Set P, IsOpen Vy ∧ p₀ ∈ Vy ∧ ∃ dy : ENNReal, 0 < dy ∧
        ∀ p ∈ Vy, ∀ z : Y, edist z y < dy → (p, z) ∈ D →
          edist (F (p, z)) (F (p₀, y)) < r := by
      intro y hy
      have hcw : ContinuousWithinAt F D (p₀, y) := hF (p₀, y) (hKD y hy)
      have hmem : F ⁻¹' EMetric.ball (F (p₀, y)) r ∈ nhdsWithin (p₀, y) D :=
        hcw (EMetric.isOpen_ball.mem_nhds (EMetric.mem_ball_self hr))
      rw [mem_nhdsWithin] at hmem
      obtain ⟨W, hWopen, hWmem, hWsub⟩ := hmem
      have hWnhds : W ∈ 𝓝 p₀ ×ˢ 𝓝 y := by
        rw [← nhds_prod_eq]
        exact hWopen.mem_nhds hWmem
      rw [Filter.mem_prod_iff] at hWnhds
      obtain ⟨V₁, hV₁, U₁, hU₁, hVU⟩ := hWnhds
      obtain ⟨Vy, hVy_sub, hVy_open, hp₀Vy⟩ := mem_nhds_iff.mp hV₁
      obtain ⟨dy, hdy_pos, hdy_sub⟩ := EMetric.mem_nhds_iff.mp hU₁
      refine ⟨Vy, hVy_open, hp₀Vy, dy, hdy_pos, fun p hp z hz hD => ?_⟩
      exact hWsub ⟨hVU ⟨hVy_sub hp, hdy_sub hz⟩, hD⟩
    choose Vy hVy_open hp₀Vy dy hdy_pos hmap using hloc
    let δy : ∀ y ∈ K, ENNReal := fun y hy => dy y hy / 2
    have hδy_pos : ∀ y (hy : y ∈ K), 0 < δy y hy :=
      fun y hy => ENNReal.div_pos (hdy_pos y hy).ne' (by simp)
    have hcov : K ⊆ ⋃ y, ⋃ hy : y ∈ K, EMetric.ball y (δy y hy) := fun y hy =>
      Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, EMetric.mem_ball_self (hδy_pos y hy)⟩⟩
    -- Use finite subcover indexed by `K`
    let B : K → Set Y := fun y => EMetric.ball y.1 (δy y.1 y.2)
    have hcov' : K ⊆ ⋃ y : K, B y := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, EMetric.mem_ball_self (hδy_pos y hy)⟩
    obtain ⟨Fset, hFcov⟩ := hK.elim_finite_subcover B (fun _ => EMetric.isOpen_ball) hcov'
    have hFne : Fset.Nonempty := by
      obtain ⟨x, hx⟩ := hKne
      obtain ⟨y, hyF, _⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      exact ⟨y, hyF⟩
    let V : Set P := ⋂ y ∈ Fset, Vy y.1 y.2
    have hV_open : IsOpen V := isOpen_biInter_finset fun y _ => hVy_open y.1 y.2
    have hp₀V : p₀ ∈ V := Set.mem_iInter₂.mpr fun y _ => hp₀Vy y.1 y.2
    let δ : ENNReal := Fset.inf' hFne (fun y => δy y.1 y.2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFne).mpr fun y _ => hδy_pos y.1 y.2
    have hclose : ∀ p ∈ V, ∀ x ∈ K, ∀ z : Y, edist x z < δ → (p, z) ∈ D →
        edist (F (p, z)) (F (p₀, x)) < r + r := by
      intro p hp x hx z hxz hpzD
      obtain ⟨y, hyF, hxy⟩ := Set.mem_iUnion₂.mp (hFcov hx)
      have hxy' : edist x y.1 < δy y.1 y.2 := hxy
      have hδle : δ ≤ δy y.1 y.2 := Finset.inf'_le (fun y : K => δy y.1 y.2) hyF
      have hhalf : δy y.1 y.2 + δy y.1 y.2 = dy y.1 y.2 := ENNReal.add_halves _
      have hxy_d : edist x y.1 < dy y.1 y.2 := hxy'.trans_le (hhalf ▸ le_self_add)
      have hzy_d : edist z y.1 < dy y.1 y.2 := by
        calc edist z y.1 ≤ edist z x + edist x y.1 := edist_triangle z x y.1
          _ = edist x z + edist x y.1 := by rw [edist_comm z x]
          _ < δ + δy y.1 y.2 := ENNReal.add_lt_add hxz hxy'
          _ ≤ δy y.1 y.2 + δy y.1 y.2 := add_le_add_right hδle _
          _ = dy y.1 y.2 := hhalf
      have hpVy : p ∈ Vy y.1 y.2 := Set.mem_iInter₂.mp hp y hyF
      have h1 := hmap y.1 y.2 p hpVy z hzy_d hpzD
      have h2 := hmap y.1 y.2 p₀ (hp₀Vy y.1 y.2) x hxy_d (hKD x hx)
      calc edist (F (p, z)) (F (p₀, x))
          ≤ edist (F (p, z)) (F (p₀, y.1)) + edist (F (p₀, y.1)) (F (p₀, x)) :=
            edist_triangle _ _ _
        _ = edist (F (p, z)) (F (p₀, y.1)) + edist (F (p₀, x)) (F (p₀, y.1)) := by
            rw [edist_comm (F (p₀, y.1)) (F (p₀, x))]
        _ < r + r := ENNReal.add_lt_add h1 h2
    refine ⟨V, hV_open, hp₀V, δ, hδ_pos, fun p hp A hAD hAK => ?_⟩
    have hle : EMetric.hausdorffEdist ((fun y => F (p, y)) '' A)
        ((fun y => F (p₀, y)) '' K) ≤ r + r := by
      rw [EMetric.hausdorffEdist_def]
      refine max_le (iSup₂_le fun u hu => ?_) (iSup₂_le fun v hv => ?_)
      · rcases hu with ⟨z, hzA, rfl⟩
        obtain ⟨x, hxK, hzx⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hzA hAK
        rw [edist_comm] at hzx
        exact (EMetric.infEdist_le_edist_of_mem (Set.mem_image_of_mem _ hxK)).trans
          (hclose p hp x hxK z hzx (hAD z hzA)).le
      · rcases hv with ⟨x, hxK, rfl⟩
        have hKA : EMetric.hausdorffEdist K A < δ := by rwa [EMetric.hausdorffEdist_comm]
        obtain ⟨z, hzA, hxz⟩ := EMetric.exists_edist_lt_of_hausdorffEdist_lt hxK hKA
        have hdist : edist (F (p₀, x)) (F (p, z)) ≤ r + r := by
          rw [edist_comm]
          exact (hclose p hp x hxK z hxz (hAD z hzA)).le
        exact (EMetric.infEdist_le_edist_of_mem (Set.mem_image_of_mem _ hzA)).trans hdist
    exact hle.trans_lt hr2_lt
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    refine ⟨Set.univ, isOpen_univ, Set.mem_univ _, 1, zero_lt_one, fun p _ A _ hA => ?_⟩
    have hAempty : A = ∅ := by
      by_contra hAne
      obtain ⟨a, ha⟩ := Set.nonempty_iff_ne_empty.mpr hAne
      have htop : (⊤ : ENNReal) ≤ EMetric.hausdorffEdist A ∅ := by
        simpa [EMetric.infEdist_empty] using
          EMetric.infEdist_le_hausdorffEdist_of_mem (t := (∅ : Set Y)) ha
      exact not_lt_of_ge htop (hA.trans (by norm_num))
    subst hAempty
    simpa [EMetric.hausdorffEdist_self] using hε

end ParamHausdorff

section SliceContinuity

variable {g n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {X : Type} [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {ι : Type} [Fintype ι] [Nonempty ι] {α : ι → ThickeningDatum g n atlas J}

omit [Nonempty ι] in
/-- For a slice solution `t`, its graph `t.val.graph` is compact in `S.P.T × X`. -/
lemma isCompact_graph {a : ThickenedMap J β α} (S : Slice a) (t : S.Solutions) :
    IsCompact t.val.graph := by
  letI := (S.P.obj t.val.base).val.curve.compactSpace_C
  have hcont_u : Continuous (fun z : (S.P.obj t.val.base).val.curve.C =>
      t.val.map (S.P.realise t.val.base z)) := by
    have hsm : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ∞
        (t.val.map ∘ (S.P.geom.norm t.val.base).ν) := t.2.2.1
    have hcomp : Continuous ((fun z => t.val.map (S.P.realise t.val.base z)) ∘
        (S.P.obj t.val.base).val.curve.ν) := by
      have heq : ((fun z => t.val.map (S.P.realise t.val.base z)) ∘
          (S.P.obj t.val.base).val.curve.ν) =
          (t.val.map ∘ (S.P.geom.norm t.val.base).ν) ∘ S.P.norm t.val.base :=
        funext fun z => congrArg t.val.map (S.P.descent t.val.base z)
      rw [heq]
      exact hsm.continuous.comp (S.P.norm t.val.base).continuous
    exact (S.P.obj t.val.base).val.curve.isQuotientMap.continuous_iff.mpr hcomp
  have hcont : Continuous (fun z : (S.P.obj t.val.base).val.curve.C =>
      ((S.P.realise t.val.base z).val, t.val.map (S.P.realise t.val.base z))) :=
    (continuous_subtype_val.comp (S.P.realise t.val.base).continuous).prod_mk hcont_u
  have hrange : t.val.graph = Set.range (fun z : (S.P.obj t.val.base).val.curve.C =>
      ((S.P.realise t.val.base z).val, t.val.map (S.P.realise t.val.base z))) := by
    ext p
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨(S.P.realise t.val.base).symm c, by simp⟩
    · rintro ⟨z, rfl⟩
      exact ⟨S.P.realise t.val.base z, rfl⟩
  rw [hrange]
  exact isCompact_range hcont

/-- Continuity of `fwd` on `U` when `τ = thickenedTopology gm` and `S.Same z (fwd z)` holds
with trivial curve isomorphism `e = refl` (in fact for any `S.Same z (fwd z)`!). -/
theorem continuousOn_fwd_of_same {a : ThickenedMap J β α} (S : Slice a)
    (gm : AN.GraphMetric (∀ i, (α i).C) X)
    {U : Set S.Solutions} (hU : IsOpen U)
    (fwd : S.Solutions → ThickenedMapSpace J β α)
    (hsame : ∀ z ∈ U, S.Same z (fwd z)) :
    @ContinuousOn _ _ _ (thickenedTopology (J := J) (β := β) (α := α) gm) fwd U := by
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology gm
  rw [continuousOn_iff_continuous_restrict]
  refine (@continuous_inf_rng _ _ (U.restrict fwd) _
    (TopologicalSpace.induced imageOf gm.hausdorffTopology)
    (TopologicalSpace.induced sAll (paramTopology α))).mpr ⟨?_, ?_⟩
  · -- Continuity of `imageOf ∘ fwd` into `gm.hausdorffTopology`
    rw [continuous_induced_rng]
    rw [@continuous_iff_continuousAt _ _ _ gm.hausdorffTopology]
    intro z₀
    have himg : ∀ z : ↥U, imageOf (fwd z.1) =
        (fun p : S.P.T × X =>
          (fun i => S.lifting (fun j => (z.1.val.pts j).val) i p.1, p.2)) '' z.1.val.graph := by
      intro z
      obtain ⟨r, hr_eq, e, _, hu, _, hφ⟩ := hsame z.1 z.2
      rw [← hr_eq]
      ext q
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨((S.P.realise z.1.val.base (e.hom x)).val, r.val.u x), ?_, ?_⟩
        · exact ⟨S.P.realise z.1.val.base (e.hom x), Prod.ext rfl (hu x)⟩
        · exact Prod.ext (funext fun i => hφ i x) rfl
      · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
        let x := e.hom.symm ((S.P.realise z.1.val.base).symm c)
        refine ⟨x, Prod.ext (funext fun i => ?_) ?_⟩
        · dsimp only
          rw [← hφ i x]
          simp [x]
        · dsimp only
          rw [← hu x]
          simp [x]
    let D : Set ((Fin (∑ i, (α i).r) → S.P.T) × (S.P.T × X)) :=
      {q | (∀ i, (S.P.F.proj q.2.1, fun j => q.1 (S.index ⟨i, j⟩)) ∈ (S.lift i).domain) ∧
           ∀ j, S.P.F.proj (q.1 j) = S.P.F.proj q.2.1}
    let F : (Fin (∑ i, (α i).r) → S.P.T) × (S.P.T × X) → (∀ i, (α i).C) × X :=
      fun q => (fun i => S.lifting q.1 i q.2.1, q.2.2)
    have hF_cont : ContinuousOn F D := by
      refine ContinuousOn.prod ?_ continuous_snd.snd.continuousOn
      refine continuousOn_pi.mpr fun i => ?_
      have hsm := (S.lift i).smooth.continuousOn
      let proj_i : (Fin (∑ k, (α k).r) → S.P.T) × (S.P.T × X) →
          (Fin (α i).r → S.P.T) × S.P.T :=
        fun q => (fun j => q.1 (S.index ⟨i, j⟩), q.2.1)
      have hproj_cont : Continuous proj_i :=
        (continuous_pi fun j => (continuous_apply (S.index ⟨i, j⟩)).comp continuous_fst).prod_mk
          (continuous_fst.comp continuous_snd)
      exact hsm.comp hproj_cont.continuousOn fun q hq => ⟨hq.1 i, fun j => hq.2 (S.index ⟨i, j⟩)⟩
    have hzD : ∀ z : ↥U, ∀ p ∈ z.1.val.graph, ((fun j => (z.1.val.pts j).val), p) ∈ D := by
      intro z p hp
      obtain ⟨_, _, _, _, _, hdom, _⟩ := hsame z.1 z.2
      obtain ⟨c, rfl⟩ := hp
      have hc : S.P.F.proj c.1 = z.1.val.base := c.2
      refine ⟨fun i => ?_, fun j => ?_⟩
      · rw [hc]; exact hdom i
      · rw [hc]; exact (z.1.val.pts j).2
    -- Show continuity at `z₀` in `gm.hausdorffTopology`
    change Filter.Tendsto (fun z : ↥U => imageOf (fwd z.1))
      (𝓝 z₀) (@nhds _ gm.hausdorffTopology (imageOf (fwd z₀.1)))
    rw [@EMetric.tendsto_nhds _ _ gm.setPseudoEMetric]
    intro ε hε
    have hK : @IsCompact _ S.metric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        z₀.1.val.graph := by
      rw [S.metric.compatible]
      exact isCompact_graph S z₀.1
    have hF' : @ContinuousOn _ _
        (@instTopologicalSpaceProd _ _
          (inferInstanceAs (TopologicalSpace (Fin (∑ i, (α i).r) → S.P.T)))
          S.metric.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F D := by
      rw [S.metric.compatible, gm.compatible]
      exact hF_cont
    obtain ⟨V_pts, hV_open, hz₀_pts, δ, hδ_pos, hbound⟩ :=
      @hausdorffEdist_param_image_lt (Fin (∑ i, (α i).r) → S.P.T) (S.P.T × X)
        ((∀ i, (α i).C) × X) _ S.metric.metric gm.metric D F hF'
        (fun j => (z₀.1.val.pts j).val) z₀.1.val.graph hK (hzD z₀) ε hε
    have hpts_cont : Continuous (fun z : ↥U => fun j => (z.1.val.pts j).val) :=
      (AN.GWTuple.continuous_pts S.input).comp (continuous_subtype_val.comp continuous_subtype_val)
    letI : TopologicalSpace (Set (S.P.T × X)) := S.metric.hausdorffTopology
    have hgr_cont : Continuous (fun z : ↥U => z.1.val.graph) :=
      (AN.GWTuple.continuous_graph S.input).comp (continuous_subtype_val.comp continuous_subtype_val)
    have h1 : ∀ᶠ z in 𝓝 z₀, (fun j => (z.1.val.pts j).val) ∈ V_pts :=
      hpts_cont.continuousAt (hV_open.mem_nhds hz₀_pts)
    have h2 : ∀ᶠ z in 𝓝 z₀,
        @EMetric.hausdorffEdist _ S.metric.metric.toPseudoEMetricSpace
          z.1.val.graph z₀.1.val.graph < δ :=
      (@EMetric.tendsto_nhds _ _ S.metric.setPseudoEMetric).mp hgr_cont.continuousAt δ hδ_pos
    filter_upwards [h1, h2] with z hz1 hz2
    change @EMetric.hausdorffEdist _ gm.metric.toPseudoEMetricSpace
      (imageOf (fwd z.1)) (imageOf (fwd z₀.1)) < ε
    rw [himg z, himg z₀]
    exact hbound _ hz1 _ (hzD z) hz2
  · -- Continuity of `sAll ∘ fwd` into `paramTopology α`
    rw [continuous_induced_rng]
    have hsAll_eq : (sAll ∘ U.restrict fwd) = fun z : ↥U => S.coeff z.1.val.param := by
      funext z
      exact (S.same_coeff (hsame z.1 z.2)).symm
    rw [hsAll_eq]
    letI : ∀ i : ι, TopologicalSpace (α i).E := fun i => moduleTopology ℝ (α i).E
    refine continuous_pi fun i => ?_
    letI : TopologicalSpace (α i).obstruction.E := moduleTopology ℝ (α i).obstruction.E
    haveI : IsModuleTopology ℝ (α i).obstruction.E := ⟨rfl⟩
    haveI : ContinuousAdd (α i).obstruction.E := IsModuleTopology.toContinuousAdd ℝ _
    haveI : ContinuousSMul ℝ (α i).obstruction.E := IsModuleTopology.toContinuousSMul ℝ _
    haveI : ContinuousNeg (α i).obstruction.E :=
      ⟨by
        have hneg : (fun a : (α i).obstruction.E => -a) = fun a => (-1 : ℝ) • a :=
          funext fun a => (neg_one_smul ℝ a).symm
        rw [hneg]
        exact continuous_const.smul continuous_id⟩
    haveI : TopologicalAddGroup (α i).obstruction.E := ⟨⟩
    let L : S.E →ₗ[ℝ] (α i).obstruction.E :=
      (LinearMap.proj i).comp S.coeff.toLinearMap
    have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
    have hsub : Continuous (fun z : ↥U => z.1.val) :=
      continuous_subtype_val.comp continuous_subtype_val
    exact hL.comp ((AN.GWTuple.continuous_param S.input).comp hsub)

end SliceContinuity

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Fwd
