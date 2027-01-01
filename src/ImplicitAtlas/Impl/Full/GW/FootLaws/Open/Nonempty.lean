import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GermMap
import ImplicitAtlas.Impl.Full.GW.FootLaws.Open.GraphClose

/-!
# Openness of the forgetful map for nonempty index sets (`I ≠ ∅`)

Proves `open_forget_nonempty`: for `I ⊆ K` with `I` nonempty, the image of any open set
`U ⊆ GWSpace data β K` intersected with `zeroLocus data β I K` under `forget` is open in
`thickenedTopology gm_I`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback

namespace ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Nonempty

variable {g n : ℕ} {V X : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [TopologicalSpace X] [ChartedSpace V X] {W : ClosedSymplectic V X}
  {atlas : ThickeningAtlas} {J : TameJ W} {β : H₂ X}
  {Idx : Type} [DecidableEq Idx] {data : Idx → ThickeningDatum g n atlas J}

/-- For a single extra datum `d` on a nonempty-index map `a_I` with fixed patch `pd i₀`, packages
the tracked intersections, exclusion neighborhood, and continuous fibre-identification germ `Ψ`
matching `φ₀` at the center. -/
private lemma single_extra_datum_setup
    {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}
    (hol : atlas.Holomorphic) (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    (a_I : StableThickened J β α) (i₀ : ι) (pd : ∀ i : ι, PatchData α a_I i)
    (d : ThickeningDatum g n atlas J)
    (h_inc : d.incident a_I.1.domain a_I.1.u) (φ₀ : a_I.1.domain.curve.C → d.C)
    (hid : d.IsFibreIdentification a_I.1.domain a_I.1.u h_inc φ₀) :
    let Q := (pd i₀).Q
    let b₀ := (pd i₀).b₀
    let u₀ := (pd i₀).u
    ∃ (y₀ : Fin d.r → (Q.obj b₀).val.curve.C)
      (U' : Set (PatchLabels Q d.r)) (Ψ : PatchLabels Q d.r × Q.T → d.C)
      (Vtr : Fin d.r → Set (ThickenedMapSpace J β α))
      (track : Fin d.r → ThickenedMapSpace J β α → Q.T)
      (H_excl : Set (ThickenedMapSpace J β α)),
      @IsOpen _ (Label.labelTop Q d.r) U' ∧
      (⟨b₀, y₀⟩ : PatchLabels Q d.r) ∈ U' ∧
      @ContinuousOn (PatchLabels Q d.r × Q.T) d.C
        (@instTopologicalSpaceProd _ _ (Label.labelTop Q d.r) _) _
        Ψ (Label.domain (P := Q) U') ∧
      (∀ w, Ψ (⟨b₀, y₀⟩, u₀ (a_I.1.φ i₀ w)) = φ₀ w) ∧
      (∀ j, @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) (Vtr j) ∧
        a_I.classOf ∈ Vtr j ∧
        @ContinuousOn _ _ (thickenedTopology (J := J) (β := β) (α := α) gm) _
          (track j) (Vtr j) ∧
        track j a_I.classOf = (Q.realise b₀ (y₀ j)).val) ∧
      @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) H_excl ∧
      a_I.classOf ∈ H_excl ∧
      ∀ (r : StableThickened J β α),
        r.classOf ∈ V_patch pd → (∀ j, r.classOf ∈ Vtr j) → r.classOf ∈ H_excl →
        ∀ (κr : MarkedCurve.Iso r.1.domain
            (dropAux (n := n) (r := (α i₀).r) (Q.obj (baseMap pd i₀ r.classOf)).val)),
          (∀ w, u₀ (r.1.φ i₀ w) = (Q.realise (baseMap pd i₀ r.classOf) (κr.hom w)).val) →
          ∃ y' : Fin d.r → (Q.obj (baseMap pd i₀ r.classOf)).val.curve.C,
            (∀ j, (Q.realise (baseMap pd i₀ r.classOf) (y' j)).val = track j r.classOf) ∧
            ((⟨baseMap pd i₀ r.classOf, y'⟩ : PatchLabels Q d.r) ∈ U' →
              ∃ h : d.incident r.1.domain r.1.u,
                d.IsFibreIdentification r.1.domain r.1.u h
                  (fun w => Ψ (⟨baseMap pd i₀ r.classOf, y'⟩, u₀ (r.1.φ i₀ w)))) := by
  classical
  letI : TopologicalSpace (ThickenedMapSpace J β α) :=
    thickenedTopology (J := J) (β := β) (α := α) gm
  haveI := W.hausdorff
  let Q := (pd i₀).Q
  haveI := Q.geom.total_hausdorff
  let b₀ := (pd i₀).b₀
  let u₀ := (pd i₀).u
  let κ := (pd i₀).κ_a
  obtain ⟨e₀, m₀, σ₀, ι₀, hφ₀⟩ := hid
  have hT : TransverseToDivisor d.D a_I.1.domain a_I.1.u :=
    ((meetsExactly_iff _ _ _ _).mp h_inc).1
  let e₁ : ↥(a_I.1.u ⁻¹' d.D.carrier) ≃ Fin d.r := e₀.trans σ₀.symm
  let z : Fin d.r → a_I.1.domain.curve.C := d.extra (A := a_I.1.domain) (u := a_I.1.u) e₁
  have hz_mem : ∀ j, a_I.1.u (z j) ∈ d.D.carrier := fun j => (e₁.symm j).property
  have hz_inj : Function.Injective z := fun _ _ h => e₁.symm.injective (Subtype.ext h)
  have hz_all : ∀ w, a_I.1.u w ∈ d.D.carrier → ∃ j, z j = w := fun w hw =>
    ⟨e₁ ⟨w, hw⟩, congrArg Subtype.val (e₁.symm_apply_apply ⟨w, hw⟩)⟩
  have hz_int : ∀ j, a_I.1.u (z j) ∈ d.D.interior := fun j =>
    ⟨hz_mem j, fun hb => by
      have : z j ∈ a_I.1.u ⁻¹' d.D.bdry := hb
      rw [hT.2.1] at this
      exact this⟩
  have hz_nspec : ∀ j, z j ∉ specialPoints a_I.1.domain := fun j => (hT.2.2 _ (hz_mem j)).1
  have hz_legal : legalMarks a_I.1.domain.curve.ν (Fin.append a_I.1.domain.mark z) :=
    d.extra_legal h_inc e₁
  have hz_auxmark : ∀ j, ι₀.hom (z j) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
    intro j
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc e₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) = z j := by
      change Fin.append a_I.1.domain.mark (d.extra (A := a_I.1.domain) (u := a_I.1.u) e₀) _ = _
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      rfl
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]; simp
    rw [h1] at h; exact h.trans h2
  have hz_oldmark : ∀ i : Fin n, ι₀.hom (a_I.1.domain.mark i) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
    intro i
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc e₀).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) = a_I.1.domain.mark i := by
      change Fin.append a_I.1.domain.mark (d.extra (A := a_I.1.domain) (u := a_I.1.u) e₀) _ = _
      rw [finSumFinEquiv_apply_left, Fin.append_left]
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]; simp
    rw [h1] at h; exact h.trans h2
  let P : Fin d.r → Q.T := fun j => u₀ (a_I.1.φ i₀ (z j))
  have hP : ∀ j, P j = (Q.realise b₀ (κ.hom (z j))).val := fun j => (pd i₀).hκ_a (z j)
  have hP_proj : ∀ j, Q.F.proj (P j) = b₀ := fun j => by
    rw [hP j]; exact (Q.realise b₀ (κ.hom (z j))).property
  have hP_inj : Function.Injective P := by
    intro j k h
    rw [hP j, hP k] at h
    exact hz_inj (κ.hom.injective ((Q.realise b₀).injective (Subtype.ext h)))
  obtain ⟨N, hN, hNdisj⟩ := (Set.finite_range P).t2_separation
  let Mk : Set Q.T := {q | ∀ k : Fin n, q ≠ Q.F.mark (Fin.castAdd (α i₀).r k) (Q.F.proj q)}
  have hMk : IsOpen Mk := by
    have heq : Mk = ⋂ k : Fin n,
        {q : Q.T | q = Q.F.mark (Fin.castAdd (α i₀).r k) (Q.F.proj q)}ᶜ := by
      ext q; simp [Mk]
    rw [heq]
    exact isOpen_iInter_of_finite fun k =>
      (isClosed_eq continuous_id
        ((Q.F.mark_continuous _).comp Q.F.proj_continuous)).isOpen_compl
  have hP_Mk : ∀ j, P j ∈ Mk := by
    intro j k h
    rw [hP_proj j, ← Q.mark b₀ (Fin.castAdd (α i₀).r k), hP j] at h
    have h' := (Q.realise b₀).injective (Subtype.ext h)
    have h'' : κ.hom (z j) = κ.hom (a_I.1.domain.mark k) := h'.trans (κ.hom_mark k).symm
    exact hz_nspec j (Or.inr ⟨k, (κ.hom.injective h'').symm⟩)
  let Reg : Set Q.T :=
    Q.F.smoothLocus 𝓘(ℝ, BaseModel g (n + (α i₀).r)) 𝓘(ℝ, TotalModel g (n + (α i₀).r))
  let Wreq : Fin d.r → Set Q.T := fun j => Reg ∩ Mk ∩ N (P j)
  have hWreq_open : ∀ j, IsOpen (Wreq j) := fun j =>
    (Q.geom.open_smooth.inter hMk).inter (hN (P j)).2
  have hP_Wreq : ∀ j, P j ∈ Wreq j := fun j =>
    ⟨⟨ChartLaws.Track.smoothLocus_of_not_special pd i₀ (hz_nspec j), hP_Mk j⟩, (hN (P j)).1⟩
  have htr := fun j => ChartLaws.Track.exists_unique_transverse_track
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic.proved
    gm pd i₀ d.D hT (z j) (hz_int j) (Wreq j) (hWreq_open j) (hP_Wreq j)
  choose Wp Vtr track hWp_open hP_Wp hWp_sub hVtr_open ha_Vtr _ htrack_cont htrack_a htrack
    using htr
  -- Closeness of the image excludes further intersections.
  let O : Set ((∀ i, (α i).C) × X) :=
    {p | p.2 ∉ d.D.carrier} ∪ {p | p.1 i₀ ∈ u₀.source ∩ u₀ ⁻¹' (⋃ j, Wp j)}
  have hO_open : IsOpen O := by
    refine (d.D.compact.isClosed.isOpen_compl.preimage continuous_snd).union ?_
    exact (u₀.continuousOn.isOpen_inter_preimage u₀.open_source
      (isOpen_iUnion hWp_open)).preimage ((continuous_apply i₀).comp continuous_fst)
  have haO : a_I.1.image ⊆ O := by
    rintro p ⟨w, rfl⟩
    by_cases hw : a_I.1.u w ∈ d.D.carrier
    · obtain ⟨j, rfl⟩ := hz_all w hw
      exact Or.inr ⟨(pd i₀).ha_mem (z j), mem_iUnion.mpr ⟨j, hP_Wp j⟩⟩
    · exact Or.inl hw
  have hball : ∃ H : Set (ThickenedMapSpace J β α), IsOpen H ∧ a_I.classOf ∈ H ∧
      ∀ y ∈ H, imageOf y ⊆ O := by
    have hK : @IsCompact ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace a_I.1.image := by
      rw [gm.compatible]; exact isCompact_image a_I.1
    have hO_gm : @IsOpen ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace O := by
      rw [gm.compatible]; exact hO_open
    letI : MetricSpace ((∀ i, (α i).C) × X) := gm.metric
    obtain ⟨δ, hδ_pos, hδ⟩ := hausdorff_subset_open_of_compact hK hO_gm haO
    refine ⟨_, isOpen_hausdorff_ball (J := J) (β := β) (α := α) gm a_I.1.image δ, ?_,
      fun y hy => hδ (imageOf y) hy⟩
    change gm.hausdorffEdist a_I.1.image a_I.1.image < ENNReal.ofReal δ
    rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
    exact ENNReal.ofReal_pos.mpr hδ_pos
  obtain ⟨H_excl, hH_open, haH, hH⟩ := hball
  -- Continuous local family germ around `⟨b₀, y₀⟩`.
  have hℓ : stableRange g (n + (α i₀).r) := markedRange_iff.mp (α i₀).range_ok
  let y₀ : Fin d.r → (Q.obj b₀).val.curve.C := fun j => κ.hom (z j)
  have hleg₀ : Label.valid (n := n) (ℓ := (α i₀).r) (P := Q) ⟨b₀, y₀⟩ :=
    ChartLaws.Foot.legal_newLabels (B := (Q.obj b₀).val) κ z hz_legal
  let hC₀ : MarkedCurve.Iso
      (⟨a_I.1.domain.curve, Fin.append a_I.1.domain.mark z, hz_legal, a_I.1.domain.genus_eq⟩ :
        MarkedCurve g (n + d.r)) (d.family.obj m₀).val :=
    { lift := ι₀.lift
      hom := ι₀.hom
      hom_ν := ι₀.hom_ν
      hom_mark := fun k => by
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        cases x with
        | inl i =>
          change ι₀.hom (Fin.append a_I.1.domain.mark z _) = _
          rw [finSumFinEquiv_apply_left, Fin.append_left, ← finSumFinEquiv_apply_left]
          exact hz_oldmark i
        | inr j =>
          change ι₀.hom (Fin.append a_I.1.domain.mark z _) = _
          rw [finSumFinEquiv_apply_right, Fin.append_right, ← finSumFinEquiv_apply_right]
          exact hz_auxmark j }
  let hmarked : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := (α i₀).r) (P := Q) ⟨b₀, y₀⟩ hleg₀) (d.family.obj m₀).val :=
    (ChartLaws.Foot.remarkIso (B := (Q.obj b₀).val) κ z hz_legal).symm.trans hC₀
  obtain ⟨U', Ψ, hU'_open, hU'_mem, hΨ_cont, hΨ_center, hΨ_fib⟩ :=
    GermMap.exists_family_germ_map hol hℓ d Q (pd i₀).hQ b₀ y₀ hleg₀ m₀ hmarked
  refine ⟨y₀, U', Ψ, Vtr, track, H_excl, hU'_open, hU'_mem, hΨ_cont, ?_,
    fun j => ⟨hVtr_open j, ha_Vtr j, htrack_cont j, (htrack_a j).trans (hP j)⟩,
    hH_open, haH, ?_⟩
  · intro w
    rw [(pd i₀).hκ_a w, hΨ_center (κ.hom w)]
    have heq : hmarked.hom (κ.hom w) = ι₀.hom w := by
      change ι₀.hom (κ.hom.symm (κ.hom w)) = ι₀.hom w
      rw [Equiv.symm_apply_apply]
    rw [heq]
    exact (hφ₀ w).symm
  · intro r _ hr_tr hr_H κr hκr
    let b := baseMap pd i₀ r.classOf
    choose z' hz'_W hz'_eq hz'_int hz'_uniq hz'_surj using
      fun j => htrack j r.classOf (hr_tr j) r rfl
    have hproj : ∀ w, Q.F.proj (u₀ (r.1.φ i₀ w)) = b := fun w => by
      rw [hκr w]; exact (Q.realise b (κr.hom w)).property
    have hz'_Wreq : ∀ j, u₀ (r.1.φ i₀ (z' j)) ∈ Wreq j := fun j => hWp_sub j (hz'_W j)
    have hz'_nspec : ∀ j, z' j ∉ specialPoints r.1.domain := by
      intro j hspec
      rcases hspec with ⟨n₁, n₂, hne, h1, h2⟩ | ⟨k, hk⟩
      · have hlift : ∀ m, r.1.domain.curve.ν m = z' j →
            (Q.geom.norm b).ν (Q.norm b (κr.lift m)) = Q.realise b (κr.hom (z' j)) := by
          intro m hm
          rw [← Q.descent, ← hm, κr.hom_ν]; rfl
        have hreg : ((Q.geom.norm b).ν (Q.norm b (κr.lift n₁))).val ∈ Reg := by
          rw [hlift n₁ h1, ← hκr]
          exact (hz'_Wreq j).1.1
        have heq := (Q.geom.norm b).unique_lift _ _ hreg ((hlift n₁ h1).trans (hlift n₂ h2).symm)
        exact hne (κr.lift.injective ((Q.norm b).injective heq))
      · refine (hz'_Wreq j).1.2 k ?_
        rw [hproj, ← Q.mark b (Fin.castAdd (α i₀).r k), hκr, ← hk, κr.hom_mark k]; rfl
    have hz'_inj : Function.Injective z' := by
      intro j k h
      by_contra hne
      have hd := hNdisj (mem_range_self j) (mem_range_self k) (hP_inj.ne hne)
      refine Set.disjoint_left.mp hd (hz'_Wreq j).2 ?_
      rw [h]; exact (hz'_Wreq k).2
    have hz'_all : ∀ w, r.1.u w ∈ d.D.carrier → ∃ j, z' j = w := by
      intro w hw
      have hmem : ((fun i => r.1.φ i w), r.1.u w) ∈ imageOf r.classOf := ⟨w, rfl⟩
      rcases hH _ hr_H hmem with h | h
      · exact (h hw).elim
      · obtain ⟨j, hj⟩ := mem_iUnion.mp h.2
        exact ⟨j, (hz'_uniq j w hj hw).symm⟩
    let y' : Fin d.r → (Q.obj b).val.curve.C := fun j => κr.hom (z' j)
    refine ⟨y', fun j => (hκr (z' j)).symm.trans (hz'_eq j), fun hy'_U' => ?_⟩
    obtain ⟨_, m, τ, i, hi⟩ := hΨ_fib ⟨b, y'⟩ hy'_U'
    exact GermMap.incident_identified_of_family_map d r.1.domain r.1.u r.1.smooth z' hz'_int
      hz'_inj hz'_all hz'_nspec (fun j => hz'_surj j (hz'_nspec j)) m τ
      (fun w => Ψ (⟨b, y'⟩, u₀ (r.1.φ i₀ w)))
      (fun hz => ⟨(ChartLaws.Foot.remarkIso (B := (Q.obj b).val) κr z' hz).trans i, fun w => by
        dsimp only [u₀]
        rw [hκr w, hi (κr.hom w)]; rfl⟩)

set_option maxHeartbeats 2000000 in
/-- For nonempty `I ⊆ K`, the forgetful map sends `U ∩ zeroLocus` to an open set in
`thickenedTopology gm_I`. -/
theorem open_forget_nonempty
    {I K : Finset Idx} (hIK : I ⊆ K) (hI : Nonempty ↥I)
    (hol : atlas.Holomorphic)
    (hst : ForgetStable (data := data) β I K hIK)
    (gm_I : AN.GraphMetric (∀ i : ↥I, (data i.1).C) X)
    (gm_K : AN.GraphMetric (∀ k : ↥K, (data k.1).C) X)
    {U : Set (GWSpace data β K)}
    (hU : @IsOpen _ (thickenedTopology (J := J) (β := β) (α := FinFam data K) gm_K) U) :
    @IsOpen _ (thickenedTopology (J := J) (β := β) (α := FinFam data I) gm_I)
      {x : GWSpace data β I | ∃ y ∈ U, ∃ hy : y ∈ zeroLocus data β I K,
        forget hst y hy = x} := by
  classical
  letI : TopologicalSpace (GWSpace data β I) :=
    thickenedTopology (J := J) (β := β) (α := FinFam data I) gm_I
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨y, hyU, hyz, rfl⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  let a_I : StableThickened J β (FinFam data I) := ⟨ThickenedMap.restrict hIK a.1 hyz, hst a hyz a.2⟩
  have hforget_a : forget hst ⟦a⟧ hyz = a_I.classOf := forget_mk hst a hyz hyz
  rw [hforget_a]
  -- Unpack `U` at `a.classOf`.
  obtain ⟨δ_K, Wp, hδ_K, hWp, hU_sub⟩ :=
    GermMap.thickenedTopology_nhds_decomp gm_K hU hyU
  -- Fix one index `i₀ ∈ I` and patch data around `a_I`.
  let i₀ : ↥I := Classical.choice hI
  let pd : ∀ i : ↥I, PatchData (FinFam data I) a_I i :=
    fun i => Classical.choice (exists_patchData hol a_I i)
  let Q := (pd i₀).Q
  let b₀ := (pd i₀).b₀
  let u₀ := (pd i₀).u
  -- Set up tracked intersections and continuous germs for each `k ∈ K \ I`.
  have hsetup := fun k : ↥(K \ I) =>
    single_extra_datum_setup hol gm_I a_I i₀ pd (data k.1)
      (a.1.incident ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩)
      (a.1.φ ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩)
      (a.1.identifies ⟨k.1, (Finset.mem_sdiff.mp k.2).1⟩)
  choose y₀ U' Ψ Vtr track H_excl hU'_open hU'_mem hΨ_cont hΨ_center hVtr hH_open haH hstep
    using hsetup
  -- Graph closeness from `gm_I` and label neighborhoods `O_k` to `gm_K`.
  obtain ⟨O_k, δ_I, hOk_prop, hδI_pos, hgraph_close⟩ :=
    GraphClose.graph_close_nonempty hIK i₀ gm_I gm_K Q u₀ b₀ a_I
      (pd i₀).ha_mem (fun w => by rw [(pd i₀).hκ_a w]; exact (Q.realise _ _).property)
      y₀ U' hU'_open hU'_mem Ψ hΨ_cont hδ_K
  -- Build the open neighborhood `V` of `a_I.classOf`.
  let W_tr : Set (GWSpace data β I) :=
    V_patch pd ∩ ⋂ k : ↥(K \ I), ⋂ j : Fin (data k.1).r, Vtr k j
  have hWtr_open : IsOpen W_tr :=
    (isOpen_V_patch gm_I pd).inter
      (isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun j => (hVtr k j).1)
  have ha_Wtr : a_I.classOf ∈ W_tr :=
    ⟨a_mem_V_patch pd, mem_iInter.mpr fun k => mem_iInter.mpr fun j => (hVtr k j).2.1⟩
  let Gk : ∀ k : ↥(K \ I), GWSpace data β I → Q.B × (Fin (data k.1).r → Q.T) :=
    fun k z => (baseMap pd i₀ z, fun j => track k j z)
  have hGk_cont : ∀ k : ↥(K \ I), ContinuousOn (Gk k) W_tr := fun k =>
    ((continuousOn_baseMap gm_I pd i₀).mono inter_subset_left).prod
      (continuousOn_pi.mpr fun j => (hVtr k j).2.2.1.mono
        (inter_subset_right.trans ((iInter_subset _ k).trans (iInter_subset _ j))))
  let W_O : Set (GWSpace data β I) := ⋂ k : ↥(K \ I), W_tr ∩ Gk k ⁻¹' O_k k
  have hWO_open : IsOpen W_O :=
    isOpen_iInter_of_finite fun k => (hGk_cont k).isOpen_inter_preimage hWtr_open (hOk_prop k).1
  have ha_WO : a_I.classOf ∈ W_O := by
    refine mem_iInter.mpr fun k => ⟨ha_Wtr, ?_⟩
    change (baseMap pd i₀ a_I.classOf, fun j => track k j a_I.classOf) ∈ O_k k
    rw [baseMap_center pd i₀]
    have htr_eq : (fun j => track k j a_I.classOf) = fun j => (Q.realise b₀ (y₀ k j)).val :=
      funext fun j => (hVtr k j).2.2.2
    rw [htr_eq]
    exact (hOk_prop k).2
  let W_excl : Set (GWSpace data β I) := ⋂ k : ↥(K \ I), H_excl k
  have hWexcl_open : IsOpen W_excl := isOpen_iInter_of_finite hH_open
  have ha_Wexcl : a_I.classOf ∈ W_excl := mem_iInter.mpr haH
  let W_hd : Set (GWSpace data β I) :=
    {z | gm_I.hausdorffEdist (imageOf z) a_I.1.image < ENNReal.ofReal δ_I}
  have hWhd_open : IsOpen W_hd := isOpen_hausdorff_ball gm_I a_I.1.image δ_I
  have ha_Whd : a_I.classOf ∈ W_hd := by
    change gm_I.hausdorffEdist a_I.1.image a_I.1.image < ENNReal.ofReal δ_I
    letI : MetricSpace ((∀ i : ↥I, (data i.1).C) × X) := gm_I.metric
    rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
    exact ENNReal.ofReal_pos.mpr hδI_pos
  have hsParam_cont : ∀ i : ↥I,
      @Continuous (GWSpace data β I) (data i.1).E _ (moduleTopology ℝ (data i.1).E)
        (sParam i) := by
    intro i
    letI : ∀ j : ↥I, TopologicalSpace (data j.1).E := fun j => moduleTopology ℝ (data j.1).E
    have hsAll : Continuous (sAll (J := J) (β := β) (α := FinFam data I)) :=
      continuous_def.mpr fun s hs => TopologicalSpace.le_def.mp inf_le_right _ ⟨s, hs, rfl⟩
    exact (continuous_apply i).comp hsAll
  let W_param : Set (GWSpace data β I) := ⋂ i : ↥I, sParam i ⁻¹' Wp (inclEmb hIK i)
  have hWparam_open : IsOpen W_param :=
    isOpen_iInter_of_finite fun i => by
      letI : TopologicalSpace (data i.1).E := moduleTopology ℝ (data i.1).E
      exact (hWp (inclEmb hIK i)).1.preimage (hsParam_cont i)
  have ha_Wparam : a_I.classOf ∈ W_param := mem_iInter.mpr fun i => (hWp (inclEmb hIK i)).2
  let V : Set (GWSpace data β I) := W_tr ∩ W_O ∩ W_excl ∩ W_hd ∩ W_param
  refine ⟨V, ?_, ?_, ⟨⟨⟨⟨ha_Wtr, ha_WO⟩, ha_Wexcl⟩, ha_Whd⟩, ha_Wparam⟩⟩
  · rintro z ⟨⟨⟨⟨hz_tr, hz_O⟩, hz_excl⟩, hz_hd⟩, hz_param⟩
    obtain ⟨r, rfl⟩ := Quotient.exists_rep z
    obtain ⟨κr, hκr⟩ := exists_fibre_iso pd i₀ hz_tr.1 r rfl
    let b := baseMap pd i₀ r.classOf
    have hstep_r := fun k : ↥(K \ I) =>
      hstep k r hz_tr.1 (fun j => mem_iInter.mp (mem_iInter.mp hz_tr.2 k) j)
        (mem_iInter.mp hz_excl k) κr hκr
    choose y' hy'_eq hy'_lift using hstep_r
    have hO_r : ∀ k : ↥(K \ I), (b, fun j => (Q.realise b (y' k j)).val) ∈ O_k k := by
      intro k
      have heq : (fun j => (Q.realise b (y' k j)).val) = fun j => track k j r.classOf :=
        funext fun j => hy'_eq k j
      rw [heq]
      exact (mem_iInter.mp hz_O k).2
    obtain ⟨hy'_U', hhd_lift⟩ := hgraph_close b y' hO_r
    have hinc_id := fun k : ↥(K \ I) => hy'_lift k (hy'_U' k)
    choose inc_sdiff hid_sdiff using hinc_id
    let inc : ∀ k : ↥K, k.1 ∉ I → (data k.1).incident r.1.domain r.1.u :=
      fun k hk => inc_sdiff ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
    let φ : ∀ k : ↥K, k.1 ∉ I → r.1.domain.curve.C → (data k.1).C :=
      fun k hk w => Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
        (⟨b, y' ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (r.1.φ i₀ w))
    let hid : ∀ k : ↥K, (hk : k.1 ∉ I) →
        (data k.1).IsFibreIdentification r.1.domain r.1.u (inc k hk) (φ k hk) :=
      fun k hk => hid_sdiff ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
    let lift := GermMap.liftStableOfIdentifications hIK r inc φ hid
    refine ⟨lift.classOf, ?_, GermMap.liftStableOfIdentifications_mem_zeroLocus hIK r inc φ hid,
      GermMap.forget_liftStableOfIdentifications hIK hst r inc φ hid⟩
    refine hU_sub lift.classOf ?_ ?_
    · have hrmem : ∀ w, r.1.φ i₀ w ∈ u₀.source := fun w => hz_tr.1 _ ⟨w, rfl⟩ i₀
      have hrproj : ∀ w, Q.F.proj (u₀ (r.1.φ i₀ w)) = b := fun w => by
        rw [hκr w]; exact (Q.realise b (κr.hom w)).property
      have hhd_K := hhd_lift r hrmem hrproj hz_hd
      have hlift_eq : imageOf lift.classOf =
          Set.range (fun w : r.1.domain.curve.C =>
            ((fun k : ↥K =>
              if hk : k.1 ∈ I then r.1.φ ⟨k.1, hk⟩ w
              else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
                (⟨b, y' ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (r.1.φ i₀ w))),
              r.1.u w)) := by
        change Set.range (fun w => ((fun k => lift.1.φ k w), lift.1.u w)) = _
        apply congrArg Set.range
        funext w; refine Prod.ext (funext fun k => ?_) rfl
        dsimp only [lift, GermMap.liftStableOfIdentifications]
        by_cases hk : k.1 ∈ I
        · simp only [dif_pos hk]
        · simp only [dif_neg hk]; rfl
      have ha_eq : imageOf a.classOf =
          Set.range (fun w : a_I.1.domain.curve.C =>
            ((fun k : ↥K =>
              if hk : k.1 ∈ I then a_I.1.φ ⟨k.1, hk⟩ w
              else Ψ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩
                (⟨b₀, y₀ ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩⟩, u₀ (a_I.1.φ i₀ w))),
              a_I.1.u w)) := by
        change Set.range (fun w => ((fun k => a.1.φ k w), a.1.u w)) = _
        apply congrArg Set.range
        funext w; refine Prod.ext (funext fun k => ?_) rfl
        by_cases hk : k.1 ∈ I
        · simp only [dif_pos hk]; rfl
        · simp only [dif_neg hk]
          exact (hΨ_center ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, hk⟩⟩ w).symm
      change gm_K.hausdorffEdist (imageOf lift.classOf) (imageOf a.classOf) < ENNReal.ofReal δ_K
      rw [hlift_eq, ha_eq]
      exact hhd_K
    · intro k
      by_cases hk : k.1 ∈ I
      · have heq : sParam k lift.classOf = sParam ⟨k.1, hk⟩ r.classOf := dif_pos hk
        rw [heq]
        exact mem_iInter.mp hz_param ⟨k.1, hk⟩
      · have h1 : sParam k lift.classOf = 0 := dif_neg hk
        have h2 : sParam k a.classOf = 0 := hyz k hk
        rw [h1, ← h2]
        exact (hWp k).2
  · exact (((hWtr_open.inter hWO_open).inter hWexcl_open).inter hWhd_open).inter hWparam_open

end ImplicitAtlas.Impl.Full.GW.FootLaws.Open.Nonempty
end
