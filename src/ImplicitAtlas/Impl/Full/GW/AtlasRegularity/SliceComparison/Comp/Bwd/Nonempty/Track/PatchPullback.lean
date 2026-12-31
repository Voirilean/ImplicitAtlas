import ImplicitAtlas.Specs.Full.GW.SliceHomeoBwdNonemptyStages
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

/-!
# Local Curve Patch Pullbacks for Nonempty Thickenings

For a nonempty finite family `α : ι → ThickeningDatum g n atlas J` and a central stable thickened
map `a`, constructs for every `i : ι` a holomorphic curve patch `Q_i` from `atlas` together with
a smooth local family isomorphism `(f_i, u_i)` from `(α i).family` to `Q_i` around `a.val.φ i`,
an open neighborhood `V_patch ∋ a.classOf` in `thickenedTopology gm`, continuous base maps
`baseMap : ThickenedMapSpace J β α → Q_i.B` on `V_patch`, and fibre curve isomorphisms `κ_i`
for every representative `r` with `r.classOf ∈ V_patch`.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW ImplicitAtlas.Full.GW.Vertical
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.ChartPDE

namespace ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback

section HausdorffOpen

/-- In any metric space, if a compact set `K` lies inside an open set `O`, then every set `S`
within sufficiently small Hausdorff distance of `K` also lies inside `O`. -/
lemma hausdorff_subset_open_of_compact {M : Type} [MetricSpace M] {K O : Set M}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ S : Set M, EMetric.hausdorffEdist S K < ENNReal.ofReal δ → S ⊆ O := by
  by_cases hKne : K.Nonempty
  · have hcov : ∀ x ∈ K, ∃ r > 0, Metric.ball x (2 * r) ⊆ O := fun x hx => by
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO x (hKO hx)
      exact ⟨r / 2, half_pos hr, by simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hsub⟩
    choose r hr_pos hr_sub using hcov
    obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover
      (fun x : K => Metric.ball x.1 (r x.1 x.2)) (fun _ => isOpen_ball)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr_pos x hx)⟩)
    have hF_ne : F.Nonempty := by
      rcases hKne with ⟨x₀, hx₀⟩
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
      have := hF_cov hx₀; simp [h] at this
    let δ : ℝ := F.inf' hF_ne (fun x => r x.1 x.2)
    have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun x _ => hr_pos x.1 x.2
    refine ⟨δ, hδ_pos, fun S hhd s hs => ?_⟩
    have hinf : EMetric.infEdist s K < ENNReal.ofReal δ :=
      lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hs) hhd
    obtain ⟨y, hyK, hdist⟩ := EMetric.infEdist_lt_iff.mp hinf
    have hdist_r : dist s y < δ := by rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff hδ_pos] at hdist
    obtain ⟨x, hxF, hyx⟩ := Set.mem_iUnion₂.mp (hF_cov hyK)
    have hδ_le : δ ≤ r x.1 x.2 := Finset.inf'_le _ hxF
    have hdsx : dist s x.1 < 2 * r x.1 x.2 := by
      calc dist s x.1 ≤ dist s y + dist y x.1 := dist_triangle s y x.1
        _ < r x.1 x.2 + r x.1 x.2 := add_lt_add (lt_of_lt_of_le hdist_r hδ_le) hyx
        _ = 2 * r x.1 x.2 := by ring
    exact hr_sub x.1 x.2 hdsx
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨1, one_pos, fun S hhd => ?_⟩
    rcases S.eq_empty_or_nonempty with rfl | ⟨s, hs⟩
    · exact empty_subset O
    · exfalso
      rw [hKne] at hhd
      have hinf := lt_of_le_of_lt (EMetric.infEdist_le_hausdorffEdist_of_mem hs) hhd
      simp at hinf

end HausdorffOpen

section PatchData

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

/-- Given `ι₁ : MarkedCurve.Iso (d.withIntersections h e) (reindex (d.family.obj m).val σ)` and
`ι₂ : AuxiliaryIso (d.family.obj m) (Q.obj b) τ`, compose and drop the `r` auxiliary marks to get
`MarkedCurve.Iso A (dropAux (Q.obj b).val)`. -/
def composeDropIso {d : ThickeningDatum g n atlas J} {A : MarkedCurve g n} {u : A.curve.C → X}
    {h : d.incident A u} {e : ↥(u ⁻¹' d.D.carrier) ≃ Fin d.r}
    {m : d.M} {σ τ : Equiv.Perm (Fin d.r)} {Q : CurvePatch g (n + d.r)} {b : Q.B}
    (ι₁ : MarkedCurve.Iso (d.withIntersections h e) (reindex (n := n) (d.family.obj m).val σ))
    (ι₂ : AuxiliaryIso (n := n) (d.family.obj m) (Q.obj b) τ) :
    MarkedCurve.Iso A (dropAux (n := n) (r := d.r) (Q.obj b).val) where
  lift := ι₁.lift.trans ι₂.lift
  hom := ι₁.hom.trans ι₂.hom
  hom_ν z := by
    change ι₂.hom (ι₁.hom (A.curve.ν z)) = (Q.obj b).val.curve.ν (ι₂.lift (ι₁.lift z))
    erw [ι₁.hom_ν z]
    exact ι₂.hom_ν (ι₁.lift z)
  hom_mark k := by
    change ι₂.hom (ι₁.hom (A.mark k)) = (Q.obj b).val.mark (Fin.castAdd d.r k)
    have h1 : A.mark k = (d.withIntersections h e).mark (Fin.castAdd d.r k) := by
      simp [ThickeningDatum.withIntersections]
    have h2 : (reindex (n := n) (d.family.obj m).val σ).mark (Fin.castAdd d.r k) =
        (d.family.obj m).val.mark (Fin.castAdd d.r k) := by
      change (d.family.obj m).val.mark (auxIndex n σ (Fin.castAdd d.r k)) = _
      have haux : auxIndex n σ (Fin.castAdd d.r k) = Fin.castAdd d.r k := by
        have hfin : (finSumFinEquiv (m := n) (n := d.r)).symm (Fin.castAdd d.r k) = Sum.inl k := by
          apply finSumFinEquiv.injective; simp
        simp [auxIndex, hfin]
      rw [haux]
    have h3 : (reindex (n := n) (Q.obj b).val τ).mark (Fin.castAdd d.r k) =
        (Q.obj b).val.mark (Fin.castAdd d.r k) := by
      change (Q.obj b).val.mark (auxIndex n τ (Fin.castAdd d.r k)) = _
      have haux : auxIndex n τ (Fin.castAdd d.r k) = Fin.castAdd d.r k := by
        have hfin : (finSumFinEquiv (m := n) (n := d.r)).symm (Fin.castAdd d.r k) = Sum.inl k := by
          apply finSumFinEquiv.injective; simp
        simp [auxIndex, hfin]
      rw [haux]
    rw [h1, ι₁.hom_mark (Fin.castAdd d.r k), h2, ι₂.hom_mark (Fin.castAdd d.r k), h3]

/-- Local holomorphic curve patch and smooth family pullback for one index `i : ι` around `a`. -/
structure PatchData (α : ι → ThickeningDatum g n atlas J) (a : StableThickened J β α) (i : ι) where
  Q : CurvePatch g (n + (α i).r)
  hQ : CurvePatchHolomorphic Q
  b₀ : Q.B
  m₀ : (α i).M
  f : PartialHomeomorph (α i).M Q.B
  u : PartialHomeomorph (α i).C Q.T
  hm₀ : m₀ ∈ f.source
  hf_m₀ : f m₀ = b₀
  hu_src : u.source = (α i).family.F.proj ⁻¹' f.source
  hu_tgt : u.target = Q.F.proj ⁻¹' f.target
  hf_smooth : ContMDiffOn 𝓘(ℝ, BaseModel g (n + (α i).r)) 𝓘(ℝ, BaseModel g (n + (α i).r)) ∞ f f.source
  hf_symm_smooth : ContMDiffOn 𝓘(ℝ, BaseModel g (n + (α i).r)) 𝓘(ℝ, BaseModel g (n + (α i).r)) ∞ f.symm f.target
  hu_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + (α i).r)) 𝓘(ℝ, TotalModel g (n + (α i).r)) ∞ u u.source
  hu_symm_smooth : ContMDiffOn 𝓘(ℝ, TotalModel g (n + (α i).r)) 𝓘(ℝ, TotalModel g (n + (α i).r)) ∞ u.symm u.target
  hfib : ∀ m ∈ f.source, ∃ (τ : Equiv.Perm (Fin (α i).r))
      (e : AuxiliaryIso (n := n) ((α i).family.obj m) (Q.obj (f m)) τ),
    ∀ x, u ((α i).family.realise m x).val = (Q.realise (f m) (e.hom x)).val
  ha_proj : ∀ z, (α i).family.F.proj (a.val.φ i z) = m₀
  κ_a : MarkedCurve.Iso a.val.domain (dropAux (n := n) (r := (α i).r) (Q.obj b₀).val)
  hκ_a : ∀ z, u (a.val.φ i z) = (Q.realise b₀ (κ_a.hom z)).val

lemma PatchData.hproj {a : StableThickened J β α} {i : ι} (pd : PatchData α a i)
    {p : (α i).C} (hp : p ∈ pd.u.source) :
    pd.Q.F.proj (pd.u p) = pd.f ((α i).family.F.proj p) := by
  have hm : (α i).family.F.proj p ∈ pd.f.source := by rwa [pd.hu_src] at hp
  obtain ⟨τ, e, he⟩ := pd.hfib _ hm
  let m := (α i).family.F.proj p
  let x := ((α i).family.realise m).symm ⟨p, rfl⟩
  have hx : ((α i).family.realise m x).val = p :=
    congrArg Subtype.val (((α i).family.realise m).apply_symm_apply ⟨p, rfl⟩)
  have hu_eq : pd.u p = (pd.Q.realise (pd.f m) (e.hom x)).val :=
    (congrArg pd.u hx.symm).trans (he x)
  rw [hu_eq]
  exact (pd.Q.realise (pd.f m) (e.hom x)).property

lemma PatchData.ha_mem {a : StableThickened J β α} {i : ι} (pd : PatchData α a i)
    (z : a.val.domain.curve.C) : a.val.φ i z ∈ pd.u.source := by
  rw [pd.hu_src, mem_preimage, pd.ha_proj z]
  exact pd.hm₀

/-- Construct `PatchData α a i` from `hol : atlas.Holomorphic` and `(α i).presentation`. -/
theorem exists_patchData (hol : atlas.Holomorphic) (a : StableThickened J β α) (i : ι) :
    Nonempty (PatchData α a i) := by
  obtain ⟨e_a, m₀, σ_a, ι_a, hφ_a⟩ := a.val.identifies i
  have hrange : stableRange g (n + (α i).r) := markedRange_iff.mp (α i).range_ok
  let y_cls : StableClasses g (n + (α i).r) :=
    DM.DMcoarsePoint (markedRelation g (n + (α i).r)) ((α i).family.obj m₀)
  let Q : CurvePatch g (n + (α i).r) := atlas.charts g (n + (α i).r) hrange y_cls
  have hQ : CurvePatchHolomorphic Q := hol g (n + (α i).r) hrange y_cls
  obtain ⟨b₀, hb₀_eq⟩ := atlas.covers g (n + (α i).r) hrange y_cls
  obtain ⟨_, ⟨iso₀, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + (α i).r)) ((α i).family.obj m₀) (Q.obj b₀)).mp
      hb₀_eq.symm
  let aux_iso₀ : AuxiliaryIso (n := n) ((α i).family.obj m₀) (Q.obj b₀) 1 :=
    { lift := iso₀.lift
      hom := iso₀.hom
      hom_ν := iso₀.hom_ν
      hom_mark := fun k => (iso₀.hom_mark k).trans (by
        change (Q.obj b₀).val.mark k = (Q.obj b₀).val.mark (auxIndex n 1 k)
        congr 1
        obtain ⟨z, rfl⟩ := (finSumFinEquiv (m := n) (n := (α i).r)).surjective k
        rcases z with j | j <;> simp [auxIndex]) }
  obtain ⟨f, u, hm₀, hf_m₀, hu_src, hu_tgt, hf_sm, hf_symm_sm, hu_sm, hu_symm_sm, hu_m₀, hfib⟩ :=
    ((α i).presentation y_cls).1 m₀ b₀ 1 aux_iso₀
  refine ⟨{
    Q := Q
    hQ := hQ
    b₀ := b₀
    m₀ := m₀
    f := f
    u := u
    hm₀ := hm₀
    hf_m₀ := hf_m₀
    hu_src := hu_src
    hu_tgt := hu_tgt
    hf_smooth := hf_sm
    hf_symm_smooth := hf_symm_sm
    hu_smooth := hu_sm
    hu_symm_smooth := hu_symm_sm
    hfib := hfib
    ha_proj := fun z => by
      rw [hφ_a z]
      exact ((α i).family.realise m₀ (ι_a.hom z)).property
    κ_a := composeDropIso ι_a aux_iso₀
    hκ_a := fun z => by
      rw [hφ_a z, hu_m₀ (ι_a.hom z)]
      rfl
  }⟩

/-- `r.val.image` is compact in `(∀ i, (α i).C) × X`. -/
lemma isCompact_image (r : ThickenedMap J β α) : IsCompact r.image := by
  have hrange : r.image =
      Set.range (fun q : r.domain.curve.surface.carrier =>
        ((fun i => r.φ i (r.domain.curve.ν q)), r.u (r.domain.curve.ν q))) := by
    ext p; constructor
    · rintro ⟨z, rfl⟩
      obtain ⟨q, rfl⟩ := r.domain.curve.ν_surjective z
      exact ⟨q, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨r.domain.curve.ν q, rfl⟩
  rw [hrange]
  have hcont : Continuous (fun q : r.domain.curve.surface.carrier =>
      ((fun i => r.φ i (r.domain.curve.ν q)), r.u (r.domain.curve.ν q))) :=
    (continuous_pi fun i => (r.identifies i).contMDiff_comp.continuous).prod_mk r.smooth.continuous
  letI : CompactSpace r.domain.curve.surface.carrier := r.domain.curve.surface.compact
  exact isCompact_range hcont

/-- `r.val.domain.curve.C` is nonempty. -/
lemma domain_nonempty (r : ThickenedMap J β α) : Nonempty r.domain.curve.C :=
  let ⟨q⟩ := r.domain.curve.surface.nonempty
  ⟨r.domain.curve.ν q⟩

/-- Open subset of `ThickenedMapSpace J β α` where every `r.val.φ i` lands inside `(pd i).u.source`. -/
def V_patch {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) :
    Set (ThickenedMapSpace J β α) :=
  {y | ∀ p ∈ imageOf y, ∀ i : ι, p.1 i ∈ (pd i).u.source}

lemma a_mem_V_patch {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) :
    a.classOf ∈ V_patch pd := by
  rintro p ⟨z, rfl⟩ i
  exact (pd i).ha_mem z

lemma isOpen_hausdorff_ball (gm : AN.GraphMetric (∀ i, (α i).C) X)
    (S₀ : Set ((∀ i, (α i).C) × X)) (δ : ℝ) :
    @IsOpen (ThickenedMapSpace J β α) (thickenedTopology (J := J) (β := β) (α := α) gm)
      (imageOf ⁻¹' {S | gm.hausdorffEdist S S₀ < ENNReal.ofReal δ}) := by
  have h1 : @IsOpen (Set ((∀ i, (α i).C) × X)) gm.hausdorffTopology
      {S | gm.hausdorffEdist S S₀ < ENNReal.ofReal δ} :=
    @EMetric.isOpen_ball _ gm.setPseudoEMetric S₀ (ENNReal.ofReal δ)
  have h2 : @IsOpen (ThickenedMapSpace J β α)
      (TopologicalSpace.induced imageOf gm.hausdorffTopology)
      (imageOf ⁻¹' {S | gm.hausdorffEdist S S₀ < ENNReal.ofReal δ}) :=
    ⟨_, h1, rfl⟩
  exact (inf_le_left : thickenedTopology (J := J) (β := β) (α := α) gm ≤ _) _ h2

lemma isOpen_V_patch (gm : AN.GraphMetric (∀ i, (α i).C) X)
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) :
    @IsOpen (ThickenedMapSpace J β α) (thickenedTopology (J := J) (β := β) (α := α) gm)
      (V_patch pd) := by
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  have hO_open : @IsOpen ((∀ i, (α i).C) × X) (@instTopologicalSpaceProd _ _ _ _)
      {p : (∀ i, (α i).C) × X | ∀ i : ι, p.1 i ∈ (pd i).u.source} := by
    have heq : {p : (∀ i, (α i).C) × X | ∀ i : ι, p.1 i ∈ (pd i).u.source} =
        ⋂ i : ι, (fun p : (∀ i, (α i).C) × X => p.1 i) ⁻¹' (pd i).u.source := by
      ext p; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i =>
      (pd i).u.open_source.preimage ((continuous_apply i).comp continuous_fst)
  rw [isOpen_iff_mem_nhds]
  intro y hy
  induction y using Quotient.inductionOn with
  | _ r =>
    have hK : @IsCompact ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace r.val.image := by
      rw [gm.compatible]; exact isCompact_image r.val
    have hO_gm : @IsOpen ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        {p : (∀ i, (α i).C) × X | ∀ i : ι, p.1 i ∈ (pd i).u.source} := by
      rw [gm.compatible]; exact hO_open
    letI : MetricSpace ((∀ i, (α i).C) × X) := gm.metric
    obtain ⟨δ, hδ_pos, hδ⟩ := hausdorff_subset_open_of_compact hK hO_gm hy
    have hpre_open := isOpen_hausdorff_ball (J := J) (β := β) (α := α) gm r.val.image δ
    refine Filter.mem_of_superset (hpre_open.mem_nhds ?_) ?_
    · change gm.hausdorffEdist r.val.image r.val.image < ENNReal.ofReal δ
      rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    · intro y' hy'
      exact hδ (imageOf y') hy'

/-- Base point in `(pd i).Q.B` associated to `y : ThickenedMapSpace J β α`. -/
def baseMap {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    (y : ThickenedMapSpace J β α) : (pd i).Q.B :=
  let r := y.out
  let z := Classical.choice (domain_nonempty r.val)
  (pd i).Q.F.proj ((pd i).u (r.val.φ i z))

lemma baseMap_eq_of_rep {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {y : ThickenedMapSpace J β α} (hy : y ∈ V_patch pd)
    (r : StableThickened J β α) (hr : r.classOf = y) (z : r.val.domain.curve.C) :
    (pd i).Q.F.proj ((pd i).u (r.val.φ i z)) = baseMap pd i y := by
  have h1 : ∀ (r₁ r₂ : StableThickened J β α), r₁.classOf = y → r₂.classOf = y →
      ∀ (z₁ : r₁.val.domain.curve.C) (z₂ : r₂.val.domain.curve.C),
        (pd i).Q.F.proj ((pd i).u (r₁.val.φ i z₁)) = (pd i).Q.F.proj ((pd i).u (r₂.val.φ i z₂)) := by
    intro r₁ r₂ hr₁ hr₂ z₁ z₂
    obtain ⟨iso⟩ := Quotient.exact (hr₁.trans hr₂.symm)
    obtain ⟨_, m₂, _, ι₂, hφ₂⟩ := r₂.val.identifies i
    have hz₁_src : r₁.val.φ i z₁ ∈ (pd i).u.source :=
      hy ((fun j => r₁.val.φ j z₁), r₁.val.u z₁) (hr₁ ▸ ⟨z₁, rfl⟩) i
    have hz₂_src : r₂.val.φ i z₂ ∈ (pd i).u.source :=
      hy ((fun j => r₂.val.φ j z₂), r₂.val.u z₂) (hr₂ ▸ ⟨z₂, rfl⟩) i
    rw [(pd i).hproj hz₁_src, (pd i).hproj hz₂_src]
    congr 1
    rw [iso.φ_eq i z₁, hφ₂ (iso.hom.hom z₁), hφ₂ z₂]
    exact (((α i).family.realise m₂ _).property).trans (((α i).family.realise m₂ _).property).symm
  exact h1 r y.out hr (Quotient.out_eq y) z (Classical.choice (domain_nonempty y.out.val))

lemma baseMap_center {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι) :
    baseMap pd i a.classOf = (pd i).b₀ := by
  let z := Classical.choice (domain_nonempty a.val)
  rw [← baseMap_eq_of_rep pd i (a_mem_V_patch pd) a rfl z, (pd i).hκ_a z]
  exact ((pd i).Q.realise (pd i).b₀ ((pd i).κ_a.hom z)).property

lemma continuousOn_baseMap (gm : AN.GraphMetric (∀ i, (α i).C) X)
    {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι) :
    @ContinuousOn (ThickenedMapSpace J β α) (pd i).Q.B
      (thickenedTopology (J := J) (β := β) (α := α) gm) _
      (baseMap pd i) (V_patch pd) := by
  letI : TopologicalSpace (ThickenedMapSpace J β α) := thickenedTopology (J := J) (β := β) (α := α) gm
  rw [_root_.continuousOn_iff]
  intro y hy W_B hWB_open hcy_WB
  induction y using Quotient.inductionOn with
  | _ r =>
    let O : Set ((∀ j, (α j).C) × X) :=
      {p | p.1 i ∈ (pd i).u.source ∧ (pd i).Q.F.proj ((pd i).u (p.1 i)) ∈ W_B}
    have hO_open : @IsOpen ((∀ j, (α j).C) × X) (@instTopologicalSpaceProd _ _ _ _) O := by
      have hsrc : @IsOpen ((∀ j, (α j).C) × X) (@instTopologicalSpaceProd _ _ _ _)
          {p | p.1 i ∈ (pd i).u.source} :=
        (pd i).u.open_source.preimage ((continuous_apply i).comp continuous_fst)
      have hcomp : ContinuousOn (fun p : (∀ j, (α j).C) × X => (pd i).Q.F.proj ((pd i).u (p.1 i)))
          {p | p.1 i ∈ (pd i).u.source} :=
        (pd i).Q.geom.projection.continuous.comp_continuousOn
          ((pd i).u.continuousOn.comp ((continuous_apply i).comp continuous_fst).continuousOn
            (fun _ hp => hp))
      exact hcomp.isOpen_inter_preimage hsrc hWB_open
    have hKO : r.val.image ⊆ O := by
      rintro p ⟨z, rfl⟩
      refine ⟨hy _ ⟨z, rfl⟩ i, ?_⟩
      dsimp only
      rw [baseMap_eq_of_rep pd i hy r rfl z]
      exact hcy_WB
    have hK : @IsCompact ((∀ j, (α j).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace r.val.image := by
      rw [gm.compatible]; exact isCompact_image r.val
    have hO_gm : @IsOpen ((∀ j, (α j).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace O := by
      rw [gm.compatible]; exact hO_open
    letI : MetricSpace ((∀ j, (α j).C) × X) := gm.metric
    obtain ⟨δ, hδ_pos, hδ⟩ := hausdorff_subset_open_of_compact hK hO_gm hKO
    have hpre_open := isOpen_hausdorff_ball (J := J) (β := β) (α := α) gm r.val.image δ
    refine ⟨_, hpre_open, ?_, ?_⟩
    · change gm.hausdorffEdist r.val.image r.val.image < ENNReal.ofReal δ
      rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
      exact ENNReal.ofReal_pos.mpr hδ_pos
    · rintro y' ⟨hy'_ball, hy'_V⟩
      let r' := y'.out
      let z' := Classical.choice (domain_nonempty r'.val)
      have hmem : ((fun j => r'.val.φ j z'), r'.val.u z') ∈ imageOf y' := by
        rw [← Quotient.out_eq y']; exact ⟨z', rfl⟩
      have hO' := hδ (imageOf y') hy'_ball hmem
      show baseMap pd i y' ∈ W_B
      rw [← baseMap_eq_of_rep pd i hy'_V r' (Quotient.out_eq y') z']
      exact hO'.2

/-- For every `y ∈ V_patch pd` and representative `r` with `r.classOf = y`, produce the marked-curve
isomorphism `κ` from `r.val.domain` to `dropAux ((pd i).Q.obj (baseMap pd i y)).val` intertwining
`(pd i).u ∘ r.val.φ i` with `(pd i).Q.realise`. -/
theorem exists_fibre_iso {a : StableThickened J β α} (pd : ∀ i : ι, PatchData α a i) (i : ι)
    {y : ThickenedMapSpace J β α} (hy : y ∈ V_patch pd)
    (r : StableThickened J β α) (hr : r.classOf = y) :
    ∃ κ : MarkedCurve.Iso r.val.domain
        (dropAux (n := n) (r := (α i).r) ((pd i).Q.obj (baseMap pd i y)).val),
      ∀ z, (pd i).u (r.val.φ i z) = ((pd i).Q.realise (baseMap pd i y) (κ.hom z)).val := by
  obtain ⟨e_r, m_r, σ_r, ι_r, hφ_r⟩ := r.val.identifies i
  let z₀ := Classical.choice (domain_nonempty r.val)
  have hz₀_src : r.val.φ i z₀ ∈ (pd i).u.source :=
    hy ((fun j => r.val.φ j z₀), r.val.u z₀) (hr ▸ ⟨z₀, rfl⟩) i
  have hm_eq : (α i).family.F.proj (r.val.φ i z₀) = m_r := by
    rw [hφ_r z₀]; exact ((α i).family.realise m_r _).property
  have hm_src : m_r ∈ (pd i).f.source := by
    rw [← hm_eq]; rwa [(pd i).hu_src] at hz₀_src
  have hfm_eq : (pd i).f m_r = baseMap pd i y := by
    rw [← hm_eq, ← (pd i).hproj hz₀_src, baseMap_eq_of_rep pd i hy r hr z₀]
  obtain ⟨τ_r, e_fib, he_fib⟩ := (pd i).hfib m_r hm_src
  have hstep : ∀ z, (pd i).u (r.val.φ i z) = ((pd i).Q.realise ((pd i).f m_r) (e_fib.hom (ι_r.hom z))).val :=
    fun z => by rw [hφ_r z, he_fib (ι_r.hom z)]
  revert hfm_eq
  generalize baseMap pd i y = b_y
  rintro rfl
  exact ⟨composeDropIso ι_r e_fib, hstep⟩

end PatchData

end ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback
end
