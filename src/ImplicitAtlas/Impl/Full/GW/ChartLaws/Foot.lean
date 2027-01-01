import ImplicitAtlas.Impl.Full.GW.ChartLaws.Track
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark
import ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Elliptic.Basic

/-!
# Openness of the footprint condition (nonempty index)

Near a stable thickened map `a` whose incidence and fibre identification hold for a further
datum `d`, both persist for every representative: the intersections with `d.D` are tracked
continuously, the marked curve is remarked at the tracked points, and the local family
isomorphism of `d` supplies the fibre identification.
-/

noncomputable section
open Set Filter Metric
open scoped Topology Manifold ContDiff Classical
open ImplicitAtlas.Full ImplicitAtlas.Full.DM ImplicitAtlas.Full.GW
open ImplicitAtlas.Impl.Full.XP.Completion.CurveFamilies
open ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Nonempty.Track.PatchPullback

namespace ImplicitAtlas.Impl.Full.GW.ChartLaws.Foot

section Remark

variable {g n ℓ r : ℕ} {A : MarkedCurve g n} {B : MarkedCurve g (n+ℓ)}

lemma newLabels_eq_comp (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) B))
    (z : Fin r → A.curve.C) :
    newLabels (n := n) (ℓ := ℓ) B (fun j => κ.hom (z j)) = κ.hom ∘ Fin.append A.mark z := by
  funext k
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
  cases x with
  | inl i =>
    simp only [newLabels, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
    rw [finSumFinEquiv_apply_left, Fin.append_left]
    exact (κ.hom_mark i).symm
  | inr j =>
    simp only [newLabels, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
    rw [finSumFinEquiv_apply_right, Fin.append_right]

lemma legal_newLabels (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) B))
    (z : Fin r → A.curve.C) (hz : legalMarks A.curve.ν (Fin.append A.mark z)) :
    legalMarks B.curve.ν (newLabels (n := n) (ℓ := ℓ) B (fun j => κ.hom (z j))) := by
  rw [newLabels_eq_comp κ z]
  exact legalMarks_map κ.lift.toEquiv κ.hom κ.hom_ν hz

/-- An isomorphism `A ≅ dropAux B` extends to `A` with the marks `z` appended and `B` remarked
at the images of `z`. -/
def remarkIso (κ : MarkedCurve.Iso A (dropAux (n := n) (r := ℓ) B))
    (z : Fin r → A.curve.C) (hz : legalMarks A.curve.ν (Fin.append A.mark z)) :
    MarkedCurve.Iso (⟨A.curve, Fin.append A.mark z, hz, A.genus_eq⟩ : MarkedCurve g (n+r))
      (remarkCurve (n := n) (ℓ := ℓ) B (fun j => κ.hom (z j)) (legal_newLabels κ z hz)) where
  lift := κ.lift
  hom := κ.hom
  hom_ν := κ.hom_ν
  hom_mark k := (congrFun (newLabels_eq_comp κ z) k).symm

end Remark

lemma auxIndex_cancel {n r : ℕ} (τ : Equiv.Perm (Fin r)) (k : Fin (n+r)) :
    auxIndex n τ (auxIndex n τ.symm k) = k := by
  obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := r)).surjective k
  rw [auxIndex_apply, auxIndex_apply]
  cases x <;> simp

variable {g n : ℕ} {E X : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [ChartedSpace E X] {M : ClosedSymplectic E X}
  {atlas : ThickeningAtlas} {J : TameJ M} {β : H₂ X}
  {ι : Type} [Fintype ι] {α : ι → ThickeningDatum g n atlas J}

set_option maxHeartbeats 4000000 in
/-- Incidence and fibre identification for a further datum `d` are open conditions, as soon as
there is at least one datum in the family defining the topology. -/
theorem exists_nbhd_incident_identified
    (hol : atlas.Holomorphic) (gm : AN.GraphMetric (∀ i : ι, (α i).C) X)
    (a : StableThickened J β α) (i₀ : ι)
    (d : ThickeningDatum g n atlas J)
    (h_inc : d.incident a.val.domain a.val.u)
    (φ₀ : a.val.domain.curve.C → d.C)
    (hid : d.IsFibreIdentification a.val.domain a.val.u h_inc φ₀) :
    ∃ V : Set (ThickenedMapSpace J β α),
      @IsOpen _ (thickenedTopology (J := J) (β := β) (α := α) gm) V ∧ a.classOf ∈ V ∧
      ∀ r : StableThickened J β α, r.classOf ∈ V →
        ∃ h : d.incident r.val.domain r.val.u, ∃ φ,
          d.IsFibreIdentification r.val.domain r.val.u h φ := by
  classical
  letI : TopologicalSpace (ThickenedMapSpace J β α) :=
    thickenedTopology (J := J) (β := β) (α := α) gm
  haveI := M.hausdorff
  obtain ⟨e₀, m₀, σ₀, ι₀, -⟩ := hid
  have hT : TransverseToDivisor d.D a.val.domain a.val.u :=
    ((meetsExactly_iff _ _ _ _).mp h_inc).1
  -- The intersection points, ordered so that the identification needs no permutation.
  let e₁ : ↥(a.val.u ⁻¹' d.D.carrier) ≃ Fin d.r := e₀.trans σ₀.symm
  let z : Fin d.r → a.val.domain.curve.C := d.extra (A := a.val.domain) (u := a.val.u) e₁
  have hz_mem : ∀ j, a.val.u (z j) ∈ d.D.carrier := fun j => (e₁.symm j).property
  have hz_inj : Function.Injective z := fun _ _ h => e₁.symm.injective (Subtype.ext h)
  have hz_all : ∀ w, a.val.u w ∈ d.D.carrier → ∃ j, z j = w := fun w hw =>
    ⟨e₁ ⟨w, hw⟩, congrArg Subtype.val (e₁.symm_apply_apply ⟨w, hw⟩)⟩
  have hz_int : ∀ j, a.val.u (z j) ∈ d.D.interior := fun j =>
    ⟨hz_mem j, fun hb => by
      have : z j ∈ a.val.u ⁻¹' d.D.bdry := hb
      rw [hT.2.1] at this
      exact this⟩
  have hz_nspec : ∀ j, z j ∉ specialPoints a.val.domain := fun j => (hT.2.2 _ (hz_mem j)).1
  have hz_legal : legalMarks a.val.domain.curve.ν (Fin.append a.val.domain.mark z) :=
    d.extra_legal h_inc e₁
  have hz_auxmark : ∀ j, ι₀.hom (z j) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
    intro j
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc e₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) = z j := by
      change Fin.append a.val.domain.mark (d.extra (A := a.val.domain) (u := a.val.u) e₀) _ = _
      rw [finSumFinEquiv_apply_right, Fin.append_right]
      rfl
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inr (σ₀ j) : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inr j : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]
      simp
    rw [h1] at h
    exact h.trans h2
  have hz_oldmark : ∀ i : Fin n, ι₀.hom (a.val.domain.mark i) =
      (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
    intro i
    have h := ι₀.hom_mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r))
    have h1 : (d.withIntersections h_inc e₀).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) = a.val.domain.mark i := by
      change Fin.append a.val.domain.mark (d.extra (A := a.val.domain) (u := a.val.u) e₀) _ = _
      rw [finSumFinEquiv_apply_left, Fin.append_left]
    have h2 : (reindex (n := n) (d.family.obj m₀).val σ₀).mark
        (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) =
        (d.family.obj m₀).val.mark (finSumFinEquiv (Sum.inl i : Fin n ⊕ Fin d.r)) := by
      change (d.family.obj m₀).val.mark (auxIndex n σ₀ _) = _
      rw [auxIndex_apply]
      simp
    rw [h1] at h
    exact h.trans h2
  -- The curve patches around `a`.
  let pd : ∀ i : ι, PatchData α a i := fun i => Classical.choice (exists_patchData hol a i)
  let Q := (pd i₀).Q
  haveI := Q.geom.total_hausdorff
  let κ := (pd i₀).κ_a
  let P : Fin d.r → Q.T := fun j => (pd i₀).u (a.val.φ i₀ (z j))
  have hP : ∀ j, P j = (Q.realise (pd i₀).b₀ (κ.hom (z j))).val := fun j => (pd i₀).hκ_a (z j)
  have hP_proj : ∀ j, Q.F.proj (P j) = (pd i₀).b₀ := fun j => by
    rw [hP j]; exact (Q.realise (pd i₀).b₀ (κ.hom (z j))).property
  have hP_inj : Function.Injective P := by
    intro j k h
    rw [hP j, hP k] at h
    exact hz_inj (κ.hom.injective ((Q.realise (pd i₀).b₀).injective (Subtype.ext h)))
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
    rw [hP_proj j, ← Q.mark (pd i₀).b₀ (Fin.castAdd (α i₀).r k), hP j] at h
    have h' := (Q.realise (pd i₀).b₀).injective (Subtype.ext h)
    have h'' : κ.hom (z j) = κ.hom (a.val.domain.mark k) := h'.trans (κ.hom_mark k).symm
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
    {p | p.2 ∉ d.D.carrier} ∪
      {p | p.1 i₀ ∈ (pd i₀).u.source ∩ (pd i₀).u ⁻¹' (⋃ j, Wp j)}
  have hO_open : IsOpen O := by
    refine (d.D.compact.isClosed.isOpen_compl.preimage continuous_snd).union ?_
    exact ((pd i₀).u.continuousOn.isOpen_inter_preimage (pd i₀).u.open_source
      (isOpen_iUnion hWp_open)).preimage ((continuous_apply i₀).comp continuous_fst)
  have haO : a.val.image ⊆ O := by
    rintro p ⟨w, rfl⟩
    by_cases hw : a.val.u w ∈ d.D.carrier
    · obtain ⟨j, rfl⟩ := hz_all w hw
      exact Or.inr ⟨(pd i₀).ha_mem (z j), mem_iUnion.mpr ⟨j, hP_Wp j⟩⟩
    · exact Or.inl hw
  have hball : ∃ H : Set (ThickenedMapSpace J β α), IsOpen H ∧ a.classOf ∈ H ∧
      ∀ y ∈ H, imageOf y ⊆ O := by
    have hK : @IsCompact ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace a.val.image := by
      rw [gm.compatible]; exact isCompact_image a.val
    have hO_gm : @IsOpen ((∀ i, (α i).C) × X)
        gm.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace O := by
      rw [gm.compatible]; exact hO_open
    letI : MetricSpace ((∀ i, (α i).C) × X) := gm.metric
    obtain ⟨δ, hδ_pos, hδ⟩ := hausdorff_subset_open_of_compact hK hO_gm haO
    refine ⟨_, isOpen_hausdorff_ball (J := J) (β := β) (α := α) gm a.val.image δ, ?_,
      fun y hy => hδ (imageOf y) hy⟩
    change gm.hausdorffEdist a.val.image a.val.image < ENNReal.ofReal δ
    rw [AN.GraphMetric.hausdorffEdist, EMetric.hausdorffEdist_self]
    exact ENNReal.ofReal_pos.mpr hδ_pos
  obtain ⟨H, hH_open, haH, hH⟩ := hball
  -- The family of `d` around the identified fibre, and the local remarking.
  have hr : stableRange g (n + d.r) := markedRange_iff.mp d.range_ok
  have hℓ : stableRange g (n + (α i₀).r) := markedRange_iff.mp (α i₀).range_ok
  let cls : StableClasses g (n + d.r) :=
    DM.DMcoarsePoint (markedRelation g (n + d.r)) (d.family.obj m₀)
  let Pc : CurvePatch g (n + d.r) := atlas.charts g (n + d.r) hr cls
  have hPc : CurvePatchHolomorphic Pc := hol g (n + d.r) hr cls
  obtain ⟨s₀, hs₀⟩ := atlas.covers g (n + d.r) hr cls
  obtain ⟨_, ⟨iso₀, rfl⟩, _⟩ :=
    (DM.DMcoarsePoint_eq (markedRelation g (n + d.r)) (d.family.obj m₀) (Pc.obj s₀)).mp hs₀.symm
  let aux₀ : AuxiliaryIso (n := n) (d.family.obj m₀) (Pc.obj s₀) 1 :=
    { lift := iso₀.lift
      hom := iso₀.hom
      hom_ν := iso₀.hom_ν
      hom_mark := fun k => (iso₀.hom_mark k).trans (by
        change (Pc.obj s₀).val.mark k = (Pc.obj s₀).val.mark (auxIndex n 1 k)
        congr 1
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        rcases x with j | j <;> simp [auxIndex]) }
  obtain ⟨f, ud, hm₀, hf_m₀, -, -, -, -, -, -, -, hfib⟩ := (d.presentation cls).1 m₀ s₀ 1 aux₀
  let y₀ : Fin d.r → (Q.obj (pd i₀).b₀).val.curve.C := fun j => κ.hom (z j)
  have hleg₀ : Label.valid (n := n) (ℓ := (α i₀).r) (P := Q) ⟨(pd i₀).b₀, y₀⟩ :=
    legal_newLabels (B := (Q.obj (pd i₀).b₀).val) κ z hz_legal
  -- `a` with marks appended is isomorphic to the chart curve at `s₀`.
  have hC₀ : MarkedCurve.Iso
      (⟨a.val.domain.curve, Fin.append a.val.domain.mark z, hz_legal, a.val.domain.genus_eq⟩ :
        MarkedCurve g (n + d.r)) (d.family.obj m₀).val :=
    { lift := ι₀.lift
      hom := ι₀.hom
      hom_ν := ι₀.hom_ν
      hom_mark := fun k => by
        obtain ⟨x, rfl⟩ := (finSumFinEquiv (m := n) (n := d.r)).surjective k
        cases x with
        | inl i =>
          change ι₀.hom (Fin.append a.val.domain.mark z _) = _
          rw [finSumFinEquiv_apply_left, Fin.append_left, ← finSumFinEquiv_apply_left]
          exact hz_oldmark i
        | inr j =>
          change ι₀.hom (Fin.append a.val.domain.mark z _) = _
          rw [finSumFinEquiv_apply_right, Fin.append_right, ← finSumFinEquiv_apply_right]
          exact hz_auxmark j }
  have hiso : MarkedCurve.Iso
      (Label.marked (n := n) (ℓ := (α i₀).r) (P := Q) ⟨(pd i₀).b₀, y₀⟩ hleg₀) (Pc.obj s₀).val :=
    (remarkIso (B := (Q.obj (pd i₀).b₀).val) κ z hz_legal).symm.trans (hC₀.trans iso₀)
  letI : TopologicalSpace (PatchLabels Q d.r) := Label.labelTop Q d.r
  obtain ⟨U, c, F, hU_open, hU_mem, hc_cont, -, hc_center, -, hU⟩ :=
    ImplicitAtlas.Impl.Full.GW.AtlasRegularity.SliceComparison.Comp.Bwd.Empty.Remark.exists_local_remarking
      hℓ hr Q (pd i₀).hQ Pc hPc (pd i₀).b₀ y₀ hleg₀ s₀ hiso
  have hU' : IsOpen (U ∩ c ⁻¹' f.target) :=
    hc_cont.isOpen_inter_preimage hU_open f.open_target
  obtain ⟨O', hO'_open, hO'⟩ := isOpen_induced_iff.mp hU'
  -- The neighbourhood.
  let W : Set (ThickenedMapSpace J β α) := V_patch pd ∩ ⋂ j, Vtr j
  have hW_open : IsOpen W :=
    (isOpen_V_patch gm pd).inter (isOpen_iInter_of_finite hVtr_open)
  let G : ThickenedMapSpace J β α → Q.B × (Fin d.r → Q.T) :=
    fun y => (baseMap pd i₀ y, fun j => track j y)
  have hG : ContinuousOn G W :=
    ((continuousOn_baseMap gm pd i₀).mono inter_subset_left).prod
      (continuousOn_pi.mpr fun j => (htrack_cont j).mono
        (inter_subset_right.trans (iInter_subset _ j)))
  refine ⟨W ∩ G ⁻¹' O' ∩ H, (hG.isOpen_inter_preimage hW_open hO'_open).inter hH_open,
    ⟨⟨⟨a_mem_V_patch pd, mem_iInter.mpr ha_Vtr⟩, ?_⟩, haH⟩, ?_⟩
  · have hmem : (⟨(pd i₀).b₀, y₀⟩ : PatchLabels Q d.r) ∈ U ∩ c ⁻¹' f.target := by
      refine ⟨hU_mem, ?_⟩
      change c ⟨(pd i₀).b₀, y₀⟩ ∈ f.target
      rw [hc_center, ← hf_m₀]
      exact f.map_source hm₀
    rw [← hO'] at hmem
    have heq : G a.classOf =
        ((pd i₀).b₀, fun j => (Q.realise (pd i₀).b₀ (y₀ j)).val) :=
      Prod.ext (baseMap_center pd i₀) (funext fun j => (htrack_a j).trans (hP j))
    change G a.classOf ∈ O'
    rw [heq]
    exact hmem
  rintro r ⟨⟨⟨hr_patch, hr_tr⟩, hr_O'⟩, hr_H⟩
  have hr_tr' := mem_iInter.mp hr_tr
  choose z' hz'_W hz'_eq hz'_int hz'_uniq hz'_surj using
    fun j => htrack j r.classOf (hr_tr' j) r rfl
  obtain ⟨κr, hκr⟩ := exists_fibre_iso pd i₀ hr_patch r rfl
  let b := baseMap pd i₀ r.classOf
  have hfibre : ∀ w, (pd i₀).u (r.val.φ i₀ w) = (Q.realise b (κr.hom w)).val := hκr
  have hproj : ∀ w, Q.F.proj ((pd i₀).u (r.val.φ i₀ w)) = b := fun w => by
    rw [hfibre w]; exact (Q.realise b (κr.hom w)).property
  have hz'_Wreq : ∀ j, (pd i₀).u (r.val.φ i₀ (z' j)) ∈ Wreq j := fun j => hWp_sub j (hz'_W j)
  have hz'_nspec : ∀ j, z' j ∉ specialPoints r.val.domain := by
    intro j hspec
    rcases hspec with ⟨n₁, n₂, hne, h1, h2⟩ | ⟨k, hk⟩
    · have hlift : ∀ m, r.val.domain.curve.ν m = z' j →
          (Q.geom.norm b).ν (Q.norm b (κr.lift m)) = Q.realise b (κr.hom (z' j)) := by
        intro m hm
        rw [← Q.descent, ← hm, κr.hom_ν]
        rfl
      have hreg : ((Q.geom.norm b).ν (Q.norm b (κr.lift n₁))).val ∈ Reg := by
        rw [hlift n₁ h1, ← hfibre]
        exact (hz'_Wreq j).1.1
      have heq := (Q.geom.norm b).unique_lift _ _ hreg ((hlift n₁ h1).trans (hlift n₂ h2).symm)
      exact hne (κr.lift.injective ((Q.norm b).injective heq))
    · refine (hz'_Wreq j).1.2 k ?_
      rw [hproj, ← Q.mark b (Fin.castAdd (α i₀).r k), hfibre, ← hk, κr.hom_mark k]
      rfl
  have hz'_carrier : ∀ j, r.val.u (z' j) ∈ d.D.carrier := fun j => (hz'_int j).1
  have hz'_inj : Function.Injective z' := by
    intro j k h
    by_contra hne
    have hd := hNdisj (mem_range_self j) (mem_range_self k) (hP_inj.ne hne)
    refine Set.disjoint_left.mp hd (hz'_Wreq j).2 ?_
    rw [h]
    exact (hz'_Wreq k).2
  have hz'_all : ∀ w, r.val.u w ∈ d.D.carrier → ∃ j, z' j = w := by
    intro w hw
    have hmem : ((fun i => r.val.φ i w), r.val.u w) ∈ imageOf r.classOf := ⟨w, rfl⟩
    rcases hH _ hr_H hmem with h | h
    · exact (h hw).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp h.2
      exact ⟨j, (hz'_uniq j w hj hw).symm⟩
  have hbij : Function.Bijective
      (fun j => (⟨z' j, hz'_carrier j⟩ : ↥(r.val.u ⁻¹' d.D.carrier))) := by
    refine ⟨fun j k h => hz'_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ => ?_⟩
    obtain ⟨j, hj⟩ := hz'_all w hw
    exact ⟨j, Subtype.ext hj⟩
  let e' : ↥(r.val.u ⁻¹' d.D.carrier) ≃ Fin d.r := (Equiv.ofBijective _ hbij).symm
  have hextra : d.extra (A := r.val.domain) (u := r.val.u) e' = z' := funext fun j => rfl
  have hinc : d.incident r.val.domain r.val.u := by
    refine (meetsExactly_iff _ _ _ _).mpr ⟨⟨r.val.smooth, ?_, ?_⟩, ⟨e'⟩⟩
    · refine eq_empty_of_forall_not_mem fun w hw => ?_
      have hw' : r.val.u w ∈ d.D.bdry := hw
      obtain ⟨j, rfl⟩ := hz'_all w (d.D.bdry_subset hw')
      exact (hz'_int j).2 hw'
    · intro w hw
      obtain ⟨j, rfl⟩ := hz'_all w hw
      exact ⟨hz'_nspec j, hz'_surj j (hz'_nspec j)⟩
  have hz'_legal : legalMarks r.val.domain.curve.ν (Fin.append r.val.domain.mark z') := by
    have h := d.extra_legal hinc e'
    rwa [hextra] at h
  let y' : Fin d.r → (Q.obj b).val.curve.C := fun j => κr.hom (z' j)
  have hmem : (⟨b, y'⟩ : PatchLabels Q d.r) ∈ U ∩ c ⁻¹' f.target := by
    rw [← hO']
    have heq : G r.classOf = (b, fun j => (Q.realise b (y' j)).val) :=
      Prod.ext rfl (funext fun j => (hz'_eq j).symm.trans (hfibre (z' j)))
    change (b, fun j => (Q.realise b (y' j)).val) ∈ O'
    rw [← heq]
    exact hr_O'
  obtain ⟨hz, i, -⟩ := hU _ hmem.1
  let m := f.symm (c ⟨b, y'⟩)
  have hm : m ∈ f.source := f.map_target hmem.2
  have hfm : f m = c ⟨b, y'⟩ := f.right_inv hmem.2
  obtain ⟨τ, e, -⟩ := hfib m hm
  have hstep : ∃ τ' : Equiv.Perm (Fin d.r), Nonempty (MarkedCurve.Iso
      (d.withIntersections hinc e') (reindex (n := n) (d.family.obj m).val τ')) := by
    have key : ∀ s : Pc.B, s = c ⟨b, y'⟩ →
        Nonempty (MarkedCurve.Iso (d.family.obj m).val (reindex (n := n) (Pc.obj s).val τ)) →
        ∃ τ' : Equiv.Perm (Fin d.r), Nonempty (MarkedCurve.Iso
          (d.withIntersections hinc e') (reindex (n := n) (d.family.obj m).val τ')) := by
      intro s hs ⟨e⟩
      subst hs
      have hwi : d.withIntersections hinc e' =
          (⟨r.val.domain.curve, Fin.append r.val.domain.mark z', hz'_legal,
            r.val.domain.genus_eq⟩ : MarkedCurve g (n + d.r)) := rfl
      have t : MarkedCurve.Iso (d.withIntersections hinc e') (Pc.obj (c ⟨b, y'⟩)).val := by
        rw [hwi]
        exact (remarkIso (B := (Q.obj b).val) κr z' hz'_legal).trans i
      refine ⟨τ.symm, ⟨{
        lift := t.lift.trans e.lift.symm
        hom := t.hom.trans e.hom.symm
        hom_ν := fun w => ?_
        hom_mark := fun k => ?_ }⟩⟩
      · apply e.hom.injective
        change e.hom (e.hom.symm (t.hom _)) =
          e.hom ((d.family.obj m).val.curve.ν (e.lift.symm (t.lift w)))
        rw [e.hom.apply_symm_apply, e.hom_ν, e.lift.apply_symm_apply]
        exact t.hom_ν w
      · apply e.hom.injective
        change e.hom (e.hom.symm (t.hom _)) =
          e.hom ((d.family.obj m).val.mark (auxIndex n τ.symm k))
        rw [e.hom.apply_symm_apply, t.hom_mark, e.hom_mark]
        change _ = (Pc.obj (c ⟨b, y'⟩)).val.mark (auxIndex n τ (auxIndex n τ.symm k))
        rw [auxIndex_cancel]
    exact key (f m) hfm ⟨e⟩
  obtain ⟨τ', ⟨ι'⟩⟩ := hstep
  exact ⟨hinc, fun x => (d.family.realise m (ι'.hom x)).val, e', m, τ', ι', fun _ => rfl⟩

end ImplicitAtlas.Impl.Full.GW.ChartLaws.Foot
end
