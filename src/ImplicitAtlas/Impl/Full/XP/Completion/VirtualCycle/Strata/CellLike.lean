import ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata.Manifold

/-!
# Cell-like stratifications (Pardon Def. 6.1.2 and Lemma 6.1.5)
-/

noncomputable section

open Set Topology Function

namespace ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

open ImplicitAtlas.Full.VA
open ImplicitAtlas.Impl.Full.MC.SameDimensionOpen (isOpen_image_of_injOn)

variable {M S : Type} [TopologicalSpace M] [PartialOrder S] (σ : Stratification M S) (n : ℤ)

/-! ### Definition 6.1.2: pullback and restrictions -/

theorem cellLike_pullback {M' : Type} [TopologicalSpace M'] (f : M' → M) (hf : IsOpenEmbedding f)
    (h : IsCellLike σ n) : IsCellLike (σ.pullback f hf.continuous) n :=
  ⟨manifold_comp f hf h.1, fun s =>
    manifold_comp ((closedStratum σ s).restrictPreimage f) (hf.restrictPreimage _) (h.2 s)⟩

/-- A closed stratum of `X_{≤s}` is a closed stratum of `X`. -/
def closedStratumHomeo (s : S) (t : {t : S // t ≤ s}) :
    ↥(closedStratum (σ.restrictClosed s) t) ≃ₜ ↥(closedStratum σ t.val) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, le_trans (show σ.level y.val ≤ t.val from y.property) t.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem cellLike_restrictClosed (s : S) (h : IsCellLike σ n) :
    IsCellLike (σ.restrictClosed s) (σ.dim s) :=
  ⟨h.2 s, fun t => manifold_comp (closedStratumHomeo σ s t)
    (closedStratumHomeo σ s t).isOpenEmbedding (h.2 t.val)⟩

/-- A closed stratum of `∂X` is a closed stratum of `X`. -/
def boundaryStratumHomeo (s : σ.boundary) :
    ↥(closedStratum σ.restrictBoundary s) ≃ₜ ↥(closedStratum σ s.val) where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, σ.boundary_downward (show σ.level y.val ≤ s.val from y.property) s.property⟩,
    y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem cellLike_restrictBoundary (h : IsCellLike σ n) :
    IsCellLike σ.restrictBoundary (n - 1) := by
  refine ⟨⟨isClosed_boundarySet σ.restrictBoundary, fun p => ?_⟩, fun s => ?_⟩
  · have hp : p ∉ boundarySet σ.restrictBoundary := fun hp => hp
    rcases h.1.2 p.val with ⟨hpB, _⟩ | ⟨_, m, hm, e, hpe, he⟩
    · exact absurd p.property hpB
    obtain ⟨b, hbs, -⟩ := exists_bdChart e he p hpe
    refine Or.inl ⟨hp, m, by omega, b, ?_, fun z _ hz => hz⟩
    rw [hbs]; exact hpe
  · exact manifold_comp (boundaryStratumHomeo σ s)
      (boundaryStratumHomeo σ s).isOpenEmbedding (h.2 s.val)

/-! ### Lemma 6.1.5: charts at a point -/

theorem exists_embed (hσ : IsCellLike σ n) (p : M) :
    ∃ k : ℕ, (k : ℤ) = n ∧ ∃ N : Set M, IsOpen N ∧ p ∈ N ∧
      ∃ h : M → (Fin k → ℝ), ContinuousOn h N ∧ InjOn h N := by
  rcases hσ.1.2 p with ⟨_, m, hm, e, hpe, _⟩ | ⟨_, m, hm, e, hpe, _⟩
  · refine ⟨m, hm, e.source, e.open_source, hpe, fun z => coords m (e z),
      (coords m).continuous.comp_continuousOn e.continuousOn, ?_⟩
    intro a ha b hb hab
    exact e.injOn ha hb ((coords m).injective hab)
  · refine ⟨m + 1, by push_cast; omega, e.source, e.open_source, hpe, fun z => halfCoord m (e z),
      (continuous_halfCoord m).comp_continuousOn e.continuousOn, ?_⟩
    intro a ha b hb hab
    exact e.injOn ha hb (halfCoord_injective m hab)

theorem exists_stratumChart (hσ : IsCellLike σ n) {s : S} {p : M} (hp : σ.level p = s) :
    ∃ k : ℕ, (k : ℤ) = σ.dim s ∧ ∃ κ : PartialHomeomorph ↥(closedStratum σ s) (VFC.Rn k),
      (⟨p, le_of_eq hp⟩ : ↥(closedStratum σ s)) ∈ κ.source := by
  rcases (hσ.2 s).2 ⟨p, le_of_eq hp⟩ with ⟨_, m, hm, e, hpe, _⟩ | ⟨h, _⟩
  · exact ⟨m, hm, e, hpe⟩
  · exact absurd (show σ.level p < s from h) (by rw [hp]; exact lt_irrefl s)

theorem mem_face {s t : S} (hst : s < t) {p : M} (hp : σ.level p = s) : p ∈ closedStratum σ t := by
  show σ.level p ≤ t
  rw [hp]; exact hst.le

theorem exists_faceChart (hσ : IsCellLike σ n) {s t : S} (hst : s < t) {p : M}
    (hp : σ.level p = s) :
    ∃ m : ℕ, (m : ℤ) + 1 = σ.dim t ∧
      ∃ c : PartialHomeomorph ↥(closedStratum σ t) (Set.Ici (0 : ℝ) × VFC.Rn m),
        (⟨p, mem_face σ hst hp⟩ : ↥(closedStratum σ t)) ∈ c.source ∧
        ∀ z ∈ c.source, σ.level z.val < t ↔ (c z).1.val = 0 := by
  have h1 : σ.level p < t := by rw [hp]; exact hst
  rcases (hσ.2 t).2 ⟨p, mem_face σ hst hp⟩ with ⟨h, _⟩ | ⟨_, m, hm, e, hpe, he⟩
  · exact absurd h1 h
  · exact ⟨m, hm, e, hpe, he⟩

/-- Every neighbourhood of a point of `M_s` meets `M_t` for `s < t`. -/
theorem near_level (hσ : IsCellLike σ n) {s t : S} (hst : s < t) {p : M} (hp : σ.level p = s)
    {U : Set M} (hU : IsOpen U) (hpU : p ∈ U) : ∃ z ∈ U, σ.level z = t := by
  obtain ⟨m, hm, c, hpc, hc⟩ := exists_faceChart σ n hσ hst hp
  have h0 : (c ⟨p, mem_face σ hst hp⟩).1.val = 0 :=
    (hc _ hpc).1 (show σ.level p < t by rw [hp]; exact hst)
  have hT : IsOpen (c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' U)) :=
    c.isOpen_inter_preimage_symm (hU.preimage continuous_subtype_val)
  have hqT : c ⟨p, mem_face σ hst hp⟩ ∈ c.target ∩ c.symm ⁻¹' (Subtype.val ⁻¹' U) := by
    refine ⟨c.map_source hpc, ?_⟩
    show (c.symm (c ⟨p, mem_face σ hst hp⟩)).val ∈ U
    rw [c.left_inv hpc]; exact hpU
  obtain ⟨r, hr, hrT⟩ := half_pos_mem hT _ hqT h0
  refine ⟨(c.symm (⟨r, hr.le⟩, (c ⟨p, mem_face σ hst hp⟩).2)).val, hrT.2, ?_⟩
  have hz := c.map_target hrT.1
  refine (lt_or_eq_of_le (c.symm (⟨r, hr.le⟩, (c ⟨p, mem_face σ hst hp⟩).2)).property).resolve_left
    fun hlt => ?_
  have := (hc _ hz).1 hlt
  rw [c.right_inv hrT.1] at this
  exact hr.ne' this

theorem dim_lt (hσ : IsCellLike σ n) {s t : S} (hst : s < t)
    (hne : (openStratum σ s).Nonempty) : σ.dim s < σ.dim t := by
  obtain ⟨p, hp⟩ := hne
  replace hp : σ.level p = s := hp
  obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
  obtain ⟨m, hm, c, hpc, hc⟩ := exists_faceChart σ n hσ hst hp
  let ι : ↥(closedStratum σ s) → ↥(closedStratum σ t) := fun x =>
    ⟨x.val, le_trans (show σ.level x.val ≤ s from x.property) hst.le⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hι0 : ∀ x : ↥(closedStratum σ s), ι x ∈ c.source → (c (ι x)).1.val = 0 := fun x hx =>
    (hc _ hx).1 (lt_of_le_of_lt (show σ.level x.val ≤ s from x.property) hst)
  have hcont : ContinuousOn (fun x => coords m (c (ι x)).2) (ι ⁻¹' c.source) :=
    (coords m).continuous.comp_continuousOn (continuous_snd.comp_continuousOn
      (c.continuousOn.comp hι.continuousOn fun x hx => hx))
  have hinj : InjOn (fun x => coords m (c (ι x)).2) (ι ⁻¹' c.source) := by
    intro a ha b hb hab
    have h1 : c (ι a) = c (ι b) :=
      Prod.ext (Subtype.ext ((hι0 a ha).trans (hι0 b hb).symm)) ((coords m).injective hab)
    have h2 : ι a = ι b := c.injOn ha hb h1
    have h3 : a.val = b.val := congrArg (fun w : ↥(closedStratum σ t) => w.val) h2
    exact Subtype.ext h3
  have hk' : k ≤ m := chart_dim κ hpκ (c.open_source.preimage hι) hpc _ hcont hinj
  omega

/-- Lemma 6.1.5 (ii). -/
theorem dim_le (hσ : IsCellLike σ n) {s : S} (hne : (openStratum σ s).Nonempty) :
    σ.dim s ≤ n := by
  obtain ⟨p, hp⟩ := hne
  replace hp : σ.level p = s := hp
  obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
  obtain ⟨k', hk', N, hN, hpN, h, hc, hi⟩ := exists_embed σ n hσ p
  have : k ≤ k' := chart_dim κ hpκ (N := Subtype.val ⁻¹' N) (hN.preimage continuous_subtype_val)
    hpN (fun x => h x.val) (hc.comp continuous_subtype_val.continuousOn fun x hx => hx)
    (fun a ha b hb hab => Subtype.ext (hi ha hb hab))
  omega

/-- Lemma 6.1.5 (iii). -/
theorem isOpen_top (hσ : IsCellLike σ n) {s : S} (hs : σ.dim s = n) :
    IsOpen (openStratum σ s) := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  replace hp : σ.level p = s := hp
  obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
  rcases hσ.1.2 p with ⟨_, m, hm, e, hpe, _⟩ | ⟨hpB, m, hm, e, hpe, he⟩
  · have hmk : m = k := by omega
    subst hmk
    let h : ↥(closedStratum σ s) → (Fin m → ℝ) := fun x => coords m (e x.val)
    let N : Set ↥(closedStratum σ s) := Subtype.val ⁻¹' e.source
    have hN : IsOpen N := e.open_source.preimage continuous_subtype_val
    have hg : ContinuousOn (fun z => coords m (e z)) e.source :=
      (coords m).continuous.comp_continuousOn e.continuousOn
    have hc : ContinuousOn h N := hg.comp continuous_subtype_val.continuousOn fun x hx => hx
    have hi : InjOn h N := fun a ha b hb hab =>
      Subtype.ext (e.injOn ha hb ((coords m).injective hab))
    have ho := chart_open κ hN h hc hi
    have hU : IsOpen (e.source ∩ (fun z => coords m (e z)) ⁻¹' (h '' (N ∩ κ.source))) :=
      hg.isOpen_inter_preimage e.open_source ho
    have hpU : p ∈ e.source ∩ (fun z => coords m (e z)) ⁻¹' (h '' (N ∩ κ.source)) :=
      ⟨hpe, ⟨p, le_of_eq hp⟩, ⟨hpe, hpκ⟩, rfl⟩
    refine Filter.mem_of_superset
      ((hU.inter (σ.upper_open s)).mem_nhds ⟨hpU, le_of_eq hp.symm⟩) ?_
    rintro z ⟨⟨hze, x, ⟨hxN, _⟩, hx⟩, hzs⟩
    have hxz : x.val = z := e.injOn hxN hze ((coords m).injective hx)
    have hxs : σ.level x.val ≤ s := x.property
    rw [hxz] at hxs
    exact le_antisymm hxs hzs
  · exfalso
    have hmk : k = m + 1 := by omega
    subst hmk
    let h : ↥(closedStratum σ s) → (Fin (m + 1) → ℝ) := fun x => halfCoord m (e x.val)
    let N : Set ↥(closedStratum σ s) := Subtype.val ⁻¹' e.source
    have hN : IsOpen N := e.open_source.preimage continuous_subtype_val
    have hg : ContinuousOn (fun z => halfCoord m (e z)) e.source :=
      (continuous_halfCoord m).comp_continuousOn e.continuousOn
    have hc : ContinuousOn h N := hg.comp continuous_subtype_val.continuousOn fun x hx => hx
    have hi : InjOn h N := fun a ha b hb hab =>
      Subtype.ext (e.injOn ha hb (halfCoord_injective m hab))
    have ho := chart_open κ hN h hc hi
    have hmem : (⟨p, le_of_eq hp⟩ : ↥(closedStratum σ s)) ∈ N ∩ κ.source := ⟨hpe, hpκ⟩
    refine open_pos ho 0 (fun y hy => ?_) (mem_image_of_mem h hmem) ((he p hpe).1 hpB)
    obtain ⟨x, -, rfl⟩ := hy
    exact (e x.val).1.property

/-- Lemma 6.1.5 (iv). -/
theorem unique_above (hσ : IsCellLike σ n) {s : S} (hs : σ.dim s = n - 1) (hsB : s ∈ σ.boundary)
    (hne : (openStratum σ s).Nonempty) : ∃! t : S, s < t := by
  have hne' := hne
  obtain ⟨p, hp⟩ := hne
  replace hp : σ.level p = s := hp
  obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
  have hpB : p ∈ boundarySet σ := show σ.level p ∈ σ.boundary by rw [hp]; exact hsB
  rcases hσ.1.2 p with ⟨h, _⟩ | ⟨_, m, hm, e, hpe, he⟩
  · exact absurd hpB h
  have hmk : k = m := by omega
  subst hmk
  have hCB : ∀ z, σ.level z ≤ s → z ∈ boundarySet σ := fun z hz => σ.boundary_downward hz hsB
  let h : ↥(closedStratum σ s) → (Fin k → ℝ) := fun x => coords k (e x.val).2
  let N : Set ↥(closedStratum σ s) := Subtype.val ⁻¹' e.source
  have hN : IsOpen N := e.open_source.preimage continuous_subtype_val
  have hg : ContinuousOn (fun z => coords k (e z).2) e.source :=
    (coords k).continuous.comp_continuousOn (continuous_snd.comp_continuousOn e.continuousOn)
  have hc : ContinuousOn h N := hg.comp continuous_subtype_val.continuousOn fun x hx => hx
  have h0 : ∀ z, σ.level z ≤ s → z ∈ e.source → (e z).1.val = 0 := fun z hz hze =>
    (he z hze).1 (hCB z hz)
  have hi : InjOn h N := by
    intro a ha b hb hab
    refine Subtype.ext (e.injOn ha hb (Prod.ext (Subtype.ext ?_) ((coords k).injective hab)))
    rw [h0 _ a.property ha, h0 _ b.property hb]
  have ho := chart_open κ hN h hc hi
  let V : Set M := e.source ∩ (fun z => coords k (e z).2) ⁻¹' (h '' (N ∩ κ.source))
  have hV : IsOpen V := hg.isOpen_inter_preimage e.open_source ho
  have hpV : p ∈ V := ⟨hpe, ⟨p, le_of_eq hp⟩, ⟨hpe, hpκ⟩, rfl⟩
  have hVs : ∀ z ∈ V, z ∈ boundarySet σ → σ.level z ≤ s := by
    rintro z ⟨hze, x, ⟨hxN, _⟩, hx⟩ hzB
    have h1 : e x.val = e z := by
      refine Prod.ext (Subtype.ext ?_) ((coords k).injective hx)
      rw [h0 _ x.property hxN, (he z hze).1 hzB]
    have hxz : x.val = z := e.injOn hxN hze h1
    have hxs : σ.level x.val ≤ s := x.property
    rwa [hxz] at hxs
  have hT : IsOpen (e.target ∩ e.symm ⁻¹' (V ∩ {x | s ≤ σ.level x})) :=
    e.isOpen_inter_preimage_symm (hV.inter (σ.upper_open s))
  have hpT : e p ∈ e.target ∩ e.symm ⁻¹' (V ∩ {x | s ≤ σ.level x}) := by
    refine ⟨e.map_source hpe, ?_⟩
    show e.symm (e p) ∈ V ∩ {x | s ≤ σ.level x}
    rw [e.left_inv hpe]; exact ⟨hpV, le_of_eq hp.symm⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hT _ hpT
  have hep : (e p).1.val = 0 := (he p hpe).1 hpB
  let f : ℝ × VFC.Rn k → Set.Ici (0 : ℝ) × VFC.Rn k := fun q =>
    (⟨max q.1 0, le_max_right q.1 0⟩, q.2)
  have hf : Continuous f :=
    ((continuous_fst.max continuous_const).subtype_mk _).prod_mk continuous_snd
  let Q : Set (ℝ × VFC.Rn k) := Ioo (0 : ℝ) ε ×ˢ Metric.ball (e p).2 ε
  have hQ : IsOpen Q := isOpen_Ioo.prod Metric.isOpen_ball
  have hQc : IsPreconnected Q := isPreconnected_Ioo.prod (convex_ball _ _).isPreconnected
  have hfQ : ∀ q ∈ Q, f q ∈ e.target ∩ e.symm ⁻¹' (V ∩ {x | s ≤ σ.level x}) := by
    intro q hq
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, Metric.mem_ball.1 hq.2⟩
    show dist (max q.1 0) (e p).1.val < ε
    rw [hep, max_eq_left hq.1.1.le, Real.dist_eq, sub_zero, abs_of_pos hq.1.1]
    exact hq.1.2
  let g : ℝ × VFC.Rn k → M := fun q => e.symm (f q)
  have hgc : ContinuousOn g Q :=
    e.continuousOn_symm.comp hf.continuousOn fun q hq => (hfQ q hq).1
  have hlt : ∀ q ∈ Q, s < σ.level (g q) := by
    intro q hq
    have h1 := (hfQ q hq).2
    refine lt_of_le_of_ne h1.2 fun heq => ?_
    have h2 : g q ∈ boundarySet σ := hCB _ (le_of_eq heq.symm)
    have h3 := (he _ (e.map_target (hfQ q hq).1)).1 h2
    rw [e.right_inv (hfQ q hq).1] at h3
    have h4 : max q.1 0 = 0 := h3
    rw [max_eq_left hq.1.1.le] at h4
    exact hq.1.1.ne' h4
  have hopen : ∀ t, s < t → IsOpen (Q ∩ g ⁻¹' openStratum σ t) := by
    intro t ht
    by_cases hn : (openStratum σ t).Nonempty
    · have h1 := dim_lt σ n hσ ht hne'
      have h2 := dim_le σ n hσ hn
      exact hgc.isOpen_inter_preimage hQ (isOpen_top σ n hσ (by omega))
    · rw [not_nonempty_iff_eq_empty.1 hn, preimage_empty, inter_empty]
      exact isOpen_empty
  obtain ⟨q0, hq0⟩ : Q.Nonempty :=
    ⟨(ε / 2, (e p).2), ⟨half_pos hε, half_lt_self hε⟩, Metric.mem_ball_self hε⟩
  have ht0 : s < σ.level (g q0) := hlt q0 hq0
  have hall : ∀ q ∈ Q, σ.level (g q) = σ.level (g q0) := by
    have hsub : Q ⊆ Q ∩ g ⁻¹' openStratum σ (σ.level (g q0)) := by
      refine hQc.subset_left_of_subset_union (hopen _ ht0)
        (v := ⋃ t ∈ {t : S | s < t ∧ t ≠ σ.level (g q0)}, Q ∩ g ⁻¹' openStratum σ t)
        (isOpen_biUnion fun t ht => hopen t ht.1) ?_ ?_ ⟨q0, hq0, hq0, rfl⟩
      · rw [Set.disjoint_left]
        rintro q ⟨_, h1⟩ h2
        simp only [mem_iUnion] at h2
        obtain ⟨t, ht, _, h3⟩ := h2
        exact ht.2 (h3.symm.trans h1)
      · intro q hq
        by_cases h1 : σ.level (g q) = σ.level (g q0)
        · exact Or.inl ⟨hq, h1⟩
        · refine Or.inr ?_
          simp only [mem_iUnion]
          exact ⟨σ.level (g q), ⟨hlt q hq, h1⟩, hq, rfl⟩
    exact fun q hq => (hsub hq).2
  refine ⟨σ.level (g q0), ht0, fun u hu => ?_⟩
  have hW : IsOpen (V ∩ (e.source ∩ e ⁻¹' Metric.ball (e p) ε)) :=
    hV.inter (e.isOpen_inter_preimage Metric.isOpen_ball)
  obtain ⟨z, hz, hzu⟩ := near_level σ n hσ hu hp hW ⟨hpV, hpe, Metric.mem_ball_self hε⟩
  have hzB : z ∉ boundarySet σ := fun hzB => by
    have := hVs z hz.1 hzB
    rw [hzu] at this
    exact (lt_of_lt_of_le hu this).false
  have hz1 : 0 < (e z).1.val :=
    lt_of_le_of_ne (e z).1.property fun h1 => hzB ((he z hz.2.1).2 h1.symm)
  have hdist := hz.2.2
  rw [mem_preimage, Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hdist
  have hq : ((e z).1.val, (e z).2) ∈ Q := by
    refine ⟨⟨hz1, ?_⟩, Metric.mem_ball.2 hdist.2⟩
    have h1 : dist (e z).1.val (e p).1.val < ε := hdist.1
    rw [hep, Real.dist_eq, sub_zero, abs_of_pos hz1] at h1
    exact h1
  have hfz : f ((e z).1.val, (e z).2) = e z :=
    Prod.ext (Subtype.ext (max_eq_left hz1.le)) rfl
  have hgz : g ((e z).1.val, (e z).2) = z := by
    show e.symm (f ((e z).1.val, (e z).2)) = z
    rw [hfz, e.left_inv hz.2.1]
  have := hall _ hq
  rw [hgz, hzu] at this
  exact this

/-- A chart of dimension `a` around `p` inside a neighbourhood `C` which carries an injective map
to `ℝ^a` has open image. -/
theorem open_of_nhds {a : ℕ} (c : PartialHomeomorph M (VFC.Rn a)) {p : M} (hp : p ∈ c.source)
    {C : Set M} (hC : C ∈ 𝓝 p) (h : ↥C → (Fin a → ℝ)) {N : Set ↥C} (hN : IsOpen N)
    (hpN : (⟨p, mem_of_mem_nhds hC⟩ : ↥C) ∈ N) (hc : ContinuousOn h N) (hi : InjOn h N) :
    ∃ T : Set (Fin a → ℝ), IsOpen T ∧ h ⟨p, mem_of_mem_nhds hC⟩ ∈ T ∧ T ⊆ h '' N := by
  obtain ⟨U, hUC, hU, hpU⟩ := mem_nhds_iff.1 hC
  haveI : Nonempty ↥U := ⟨⟨p, hpU⟩⟩
  let j : PartialHomeomorph ↥U M := hU.isOpenEmbedding_subtypeVal.toPartialHomeomorph Subtype.val
  let c' := j.trans c
  let ι : ↥U → ↥C := fun z => ⟨z.val, hUC z.property⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have ho := chart_open c' (hN.preimage hι) (h ∘ ι)
    (hc.comp hι.continuousOn fun x hx => hx) (fun a ha b hb hab =>
      Subtype.ext (congrArg (fun w : ↥C => w.val) (hi ha hb hab)))
  have hp' : (⟨p, hpU⟩ : ↥U) ∈ ι ⁻¹' N ∩ c'.source := ⟨hpN, trivial, hp⟩
  refine ⟨_, ho, mem_image_of_mem (h ∘ ι) hp', ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact mem_image_of_mem h hx.1

/-- The two-sided collar of Lemma 6.1.5 (v). -/
theorem exists_collar (hσ : IsCellLike σ n) {s t₁ t₂ : S} (h₁ : s < t₁) (h₂ : s < t₂)
    (h12 : t₁ ≠ t₂) (hs : σ.dim s = n - 1) (hsB : s ∉ σ.boundary) (hd₁ : σ.dim t₁ = n)
    (hd₂ : σ.dim t₂ = n) {p : M} (hp : σ.level p = s) :
    ∃ m : ℕ, (m : ℤ) + 1 = n ∧ ∃ e : PartialHomeomorph M (ℝ × VFC.Rn m), p ∈ e.source ∧
      ∀ z ∈ e.source, (σ.level z = s ∨ σ.level z = t₁ ∨ σ.level z = t₂) ∧
        (z ∈ openStratum σ s ↔ (e z).1 = 0) ∧
        (z ∈ closedStratum σ t₁ ↔ 0 ≤ (e z).1) ∧
        (z ∈ closedStratum σ t₂ ↔ (e z).1 ≤ 0) := by
  have hn21 : ¬ t₂ ≤ t₁ := fun h => by
    have hlt := lt_of_le_of_ne h h12.symm
    obtain ⟨z, -, hz⟩ := near_level σ n hσ h₂ hp isOpen_univ trivial
    have := dim_lt σ n hσ hlt ⟨z, hz⟩
    omega
  have hn12 : ¬ t₁ ≤ t₂ := fun h => by
    have hlt := lt_of_le_of_ne h h12
    obtain ⟨z, -, hz⟩ := near_level σ n hσ h₁ hp isOpen_univ trivial
    have := dim_lt σ n hσ hlt ⟨z, hz⟩
    omega
  obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
  obtain ⟨m₁, hm₁, c₁, hpc₁, hc₁⟩ := exists_faceChart σ n hσ h₁ hp
  obtain ⟨m₂, hm₂, c₂, hpc₂, hc₂⟩ := exists_faceChart σ n hσ h₂ hp
  have e1 : m₁ = k := by omega
  have e2 : m₂ = k := by omega
  subst m₁ m₂
  have hpB : p ∉ boundarySet σ := fun h => hsB (by rw [← hp]; exact h)
  rcases hσ.1.2 p with ⟨_, a, ha, c, hpc, _⟩ | ⟨h, _⟩
  swap
  · exact absurd h hpB
  have ea : a = k + 1 := by omega
  subst ea
  refine ⟨k, by omega, ?_⟩
  let ι₁ : ↥(closedStratum σ s) → ↥(closedStratum σ t₁) := fun x =>
    ⟨x.val, le_trans (show σ.level x.val ≤ s from x.property) h₁.le⟩
  let ι₂ : ↥(closedStratum σ s) → ↥(closedStratum σ t₂) := fun x =>
    ⟨x.val, le_trans (show σ.level x.val ≤ s from x.property) h₂.le⟩
  have hι₁ : Continuous ι₁ := continuous_subtype_val.subtype_mk _
  have hι₂ : Continuous ι₂ := continuous_subtype_val.subtype_mk _
  have hιval : ∀ x y, ι₁ x = ι₁ y → x = y := fun x y h =>
    Subtype.ext (congrArg (fun w : ↥(closedStratum σ t₁) => w.val) h)
  have hιval₂ : ∀ x y, ι₂ x = ι₂ y → x = y := fun x y h =>
    Subtype.ext (congrArg (fun w : ↥(closedStratum σ t₂) => w.val) h)
  have hf0₁ : ∀ x : ↥(closedStratum σ s), ι₁ x ∈ c₁.source → (c₁ (ι₁ x)).1.val = 0 :=
    fun x hx => (hc₁ _ hx).1 (lt_of_le_of_lt (show σ.level x.val ≤ s from x.property) h₁)
  have hf0₂ : ∀ x : ↥(closedStratum σ s), ι₂ x ∈ c₂.source → (c₂ (ι₂ x)).1.val = 0 :=
    fun x hx => (hc₂ _ hx).1 (lt_of_le_of_lt (show σ.level x.val ≤ s from x.property) h₂)
  let G : Set M := {x | s ≤ σ.level x} ∩ c.source
  have hG : IsOpen G := (σ.upper_open s).inter c.open_source
  let Y : Set (VFC.Rn k) := κ.target ∩ κ.symm ⁻¹'
    (ι₁ ⁻¹' c₁.source ∩ ι₂ ⁻¹' c₂.source ∩ Subtype.val ⁻¹' G)
  have hY : IsOpen Y := κ.isOpen_inter_preimage_symm
    (((c₁.open_source.preimage hι₁).inter (c₂.open_source.preimage hι₂)).inter
      (hG.preimage continuous_subtype_val))
  let a₁ : VFC.Rn k → VFC.Rn k := fun y => (c₁ (ι₁ (κ.symm y))).2
  let a₂ : VFC.Rn k → VFC.Rn k := fun y => (c₂ (ι₂ (κ.symm y))).2
  have hκY : ContinuousOn κ.symm Y := κ.continuousOn_symm.mono inter_subset_left
  have ha₁ : ContinuousOn a₁ Y := continuous_snd.comp_continuousOn
    (c₁.continuousOn.comp (hι₁.comp_continuousOn hκY) fun y hy => hy.2.1.1)
  have ha₂ : ContinuousOn a₂ Y := continuous_snd.comp_continuousOn
    (c₂.continuousOn.comp (hι₂.comp_continuousOn hκY) fun y hy => hy.2.1.2)
  let ab : ℝ → Set.Ici (0 : ℝ) := fun r => ⟨|r|, abs_nonneg r⟩
  have hab : Continuous ab := continuous_abs.subtype_mk _
  let f₁ : ℝ × VFC.Rn k → Set.Ici (0 : ℝ) × VFC.Rn k := fun q => (ab q.1, a₁ q.2)
  let f₂ : ℝ × VFC.Rn k → Set.Ici (0 : ℝ) × VFC.Rn k := fun q => (ab q.1, a₂ q.2)
  let W0 : Set (ℝ × VFC.Rn k) := Prod.snd ⁻¹' Y
  have hW0 : IsOpen W0 := hY.preimage continuous_snd
  have hf₁ : ContinuousOn f₁ W0 := (hab.comp continuous_fst).continuousOn.prod
    (ha₁.comp continuous_snd.continuousOn fun q hq => hq)
  have hf₂ : ContinuousOn f₂ W0 := (hab.comp continuous_fst).continuousOn.prod
    (ha₂.comp continuous_snd.continuousOn fun q hq => hq)
  let T₁ : Set (Set.Ici (0 : ℝ) × VFC.Rn k) := c₁.target ∩ c₁.symm ⁻¹' (Subtype.val ⁻¹' G)
  let T₂ : Set (Set.Ici (0 : ℝ) × VFC.Rn k) := c₂.target ∩ c₂.symm ⁻¹' (Subtype.val ⁻¹' G)
  have hT₁ : IsOpen T₁ := c₁.isOpen_inter_preimage_symm (hG.preimage continuous_subtype_val)
  have hT₂ : IsOpen T₂ := c₂.isOpen_inter_preimage_symm (hG.preimage continuous_subtype_val)
  let W : Set (ℝ × VFC.Rn k) := (W0 ∩ f₁ ⁻¹' T₁) ∩ (W0 ∩ f₂ ⁻¹' T₂)
  have hWo : IsOpen W :=
    (hf₁.isOpen_inter_preimage hW0 hT₁).inter (hf₂.isOpen_inter_preimage hW0 hT₂)
  let F₁ : ℝ × VFC.Rn k → M := fun q => (c₁.symm (f₁ q)).val
  let F₂ : ℝ × VFC.Rn k → M := fun q => (c₂.symm (f₂ q)).val
  let H : ℝ × VFC.Rn k → M := fun q => if 0 ≤ q.1 then F₁ q else F₂ q
  have hF₁ : ContinuousOn F₁ W := continuous_subtype_val.comp_continuousOn
    (c₁.continuousOn_symm.comp (hf₁.mono fun q hq => hq.1.1) fun q hq => hq.1.2.1)
  have hF₂ : ContinuousOn F₂ W := continuous_subtype_val.comp_continuousOn
    (c₂.continuousOn_symm.comp (hf₂.mono fun q hq => hq.1.1) fun q hq => hq.2.2.1)
  have hz₁ : ∀ q ∈ W, q.1 = 0 → f₁ q = c₁ (ι₁ (κ.symm q.2)) := by
    intro q hq h0
    have hy : q.2 ∈ Y := hq.1.1
    refine Prod.ext (Subtype.ext ?_) rfl
    show |q.1| = (c₁ (ι₁ (κ.symm q.2))).1.val
    rw [h0, abs_zero, hf0₁ _ hy.2.1.1]
  have hz₂ : ∀ q ∈ W, q.1 = 0 → f₂ q = c₂ (ι₂ (κ.symm q.2)) := by
    intro q hq h0
    have hy : q.2 ∈ Y := hq.1.1
    refine Prod.ext (Subtype.ext ?_) rfl
    show |q.1| = (c₂ (ι₂ (κ.symm q.2))).1.val
    rw [h0, abs_zero, hf0₂ _ hy.2.1.2]
  have hF0₁ : ∀ q ∈ W, q.1 = 0 → F₁ q = (κ.symm q.2).val := by
    intro q hq h0
    have hy : q.2 ∈ Y := hq.1.1
    show (c₁.symm (f₁ q)).val = _
    rw [hz₁ q hq h0, c₁.left_inv hy.2.1.1]
  have hF0₂ : ∀ q ∈ W, q.1 = 0 → F₂ q = (κ.symm q.2).val := by
    intro q hq h0
    have hy : q.2 ∈ Y := hq.1.1
    show (c₂.symm (f₂ q)).val = _
    rw [hz₂ q hq h0, c₂.left_inv hy.2.1.2]
  have hHpos : ∀ q, 0 ≤ q.1 → H q = F₁ q := fun q h => if_pos h
  have hHneg : ∀ q, q.1 < 0 → H q = F₂ q := fun q h => if_neg (not_le.2 h)
  have hH0 : ∀ q ∈ W, q.1 = 0 → H q = (κ.symm q.2).val := fun q hq h0 => by
    rw [hHpos q (le_of_eq h0.symm), hF0₁ q hq h0]
  have hlpos : ∀ q ∈ W, 0 < q.1 → σ.level (H q) = t₁ := by
    intro q hq hr
    rw [hHpos q hr.le]
    refine (lt_or_eq_of_le (show σ.level (c₁.symm (f₁ q)).val ≤ t₁ from
      (c₁.symm (f₁ q)).property)).resolve_left fun hlt => ?_
    have h1 := (hc₁ _ (c₁.map_target hq.1.2.1)).1 hlt
    rw [c₁.right_inv hq.1.2.1] at h1
    exact (abs_pos.2 hr.ne').ne' h1
  have hlneg : ∀ q ∈ W, q.1 < 0 → σ.level (H q) = t₂ := by
    intro q hq hr
    rw [hHneg q hr]
    refine (lt_or_eq_of_le (show σ.level (c₂.symm (f₂ q)).val ≤ t₂ from
      (c₂.symm (f₂ q)).property)).resolve_left fun hlt => ?_
    have h1 := (hc₂ _ (c₂.map_target hq.2.2.1)).1 hlt
    rw [c₂.right_inv hq.2.2.1] at h1
    exact (abs_pos.2 hr.ne).ne' h1
  have hlzero : ∀ q ∈ W, q.1 = 0 → σ.level (H q) = s := by
    intro q hq h0
    have hy : q.2 ∈ Y := hq.1.1
    rw [hH0 q hq h0]
    exact le_antisymm (κ.symm q.2).property hy.2.2.1
  have hHc : ∀ q ∈ W, H q ∈ c.source := by
    intro q hq
    by_cases h : 0 ≤ q.1
    · rw [hHpos q h]; exact hq.1.2.2.2
    · rw [hHneg q (not_le.1 h)]; exact hq.2.2.2.2
  have hHcont : ContinuousOn H W := by
    refine ContinuousOn.if ?_ (hF₁.mono inter_subset_left) (hF₂.mono inter_subset_left)
    rintro q ⟨hq, hfr⟩
    have h0 : (0 : ℝ) = q.1 := frontier_le_subset_eq continuous_const continuous_fst hfr
    rw [hF0₁ q hq h0.symm, hF0₂ q hq h0.symm]
  have hinj : InjOn H W := by
    intro q hq q' hq' heq
    have hlev : σ.level (H q) = σ.level (H q') := by rw [heq]
    have hy : q.2 ∈ Y := hq.1.1
    have hy' : q'.2 ∈ Y := hq'.1.1
    rcases lt_trichotomy q.1 0 with h | h | h <;> rcases lt_trichotomy q'.1 0 with h' | h' | h'
    · rw [hHneg q h, hHneg q' h'] at heq
      have h1 : f₂ q = f₂ q' := c₂.symm.injOn hq.2.2.1 hq'.2.2.1 (Subtype.ext heq)
      have h2 : |q.1| = |q'.1| := congrArg (fun w => w.1.val) h1
      rw [abs_of_neg h, abs_of_neg h'] at h2
      have h3 : (f₂ q).2 = (f₂ q').2 := congrArg Prod.snd h1
      have h4 : c₂ (ι₂ (κ.symm q.2)) = c₂ (ι₂ (κ.symm q'.2)) :=
        Prod.ext (Subtype.ext ((hf0₂ _ hy.2.1.2).trans (hf0₂ _ hy'.2.1.2).symm)) h3
      have h5 := hιval₂ _ _ (c₂.injOn hy.2.1.2 hy'.2.1.2 h4)
      exact Prod.ext (neg_injective h2) (κ.symm.injOn hy.1 hy'.1 h5)
    · rw [hlneg q hq h, hlzero q' hq' h'] at hlev
      exact absurd hlev h₂.ne'
    · rw [hlneg q hq h, hlpos q' hq' h'] at hlev
      exact absurd hlev h12.symm
    · rw [hlzero q hq h, hlneg q' hq' h'] at hlev
      exact absurd hlev h₂.ne
    · rw [hH0 q hq h, hH0 q' hq' h'] at heq
      exact Prod.ext (h.trans h'.symm) (κ.symm.injOn hy.1 hy'.1 (Subtype.ext heq))
    · rw [hlzero q hq h, hlpos q' hq' h'] at hlev
      exact absurd hlev h₁.ne
    · rw [hlpos q hq h, hlneg q' hq' h'] at hlev
      exact absurd hlev h12
    · rw [hlpos q hq h, hlzero q' hq' h'] at hlev
      exact absurd hlev h₁.ne'
    · rw [hHpos q h.le, hHpos q' h'.le] at heq
      have h1 : f₁ q = f₁ q' := c₁.symm.injOn hq.1.2.1 hq'.1.2.1 (Subtype.ext heq)
      have h2 : |q.1| = |q'.1| := congrArg (fun w => w.1.val) h1
      rw [abs_of_pos h, abs_of_pos h'] at h2
      have h3 : (f₁ q).2 = (f₁ q').2 := congrArg Prod.snd h1
      have h4 : c₁ (ι₁ (κ.symm q.2)) = c₁ (ι₁ (κ.symm q'.2)) :=
        Prod.ext (Subtype.ext ((hf0₁ _ hy.2.1.1).trans (hf0₁ _ hy'.2.1.1).symm)) h3
      have h5 := hιval _ _ (c₁.injOn hy.2.1.1 hy'.2.1.1 h4)
      exact Prod.ext h2 (κ.symm.injOn hy.1 hy'.1 h5)
  have hopen : ∀ V : Set (ℝ × VFC.Rn k), IsOpen V → V ⊆ W → IsOpen (H '' V) := by
    intro V hV hVW
    let Φ : (Fin (k + 1) → ℝ) → ℝ × VFC.Rn k := fun v => (v 0, (coords k).symm (Fin.tail v))
    have hΦ : Continuous Φ := (continuous_apply 0).prod_mk
      ((coords k).symm.continuous.comp (continuous_pi fun j => continuous_apply _))
    have hΦinj : Injective Φ := by
      intro v w h
      have h1 : v 0 = w 0 := congrArg Prod.fst h
      have h2 : Fin.tail v = Fin.tail w := (coords k).symm.injective (congrArg Prod.snd h)
      calc v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
        _ = Fin.cons (w 0) (Fin.tail w) := by rw [h1, h2]
        _ = w := Fin.cons_self_tail w
    have hΦsurj : ∀ q, ∃ v, Φ v = q := by
      intro q
      refine ⟨Fin.cons q.1 (coords k q.2), Prod.ext rfl ?_⟩
      have ht : Fin.tail (Fin.cons q.1 (coords k q.2) : Fin (k + 1) → ℝ) = coords k q.2 :=
        Fin.tail_cons _ _
      show (coords k).symm (Fin.tail (Fin.cons q.1 (coords k q.2) : Fin (k + 1) → ℝ)) = q.2
      rw [ht]
      exact (coords k).symm_apply_apply _
    let g : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) := fun v => coords (k + 1) (c (H (Φ v)))
    have hgc : ContinuousOn g (Φ ⁻¹' V) := (coords (k + 1)).continuous.comp_continuousOn
      (c.continuousOn.comp ((hHcont.mono hVW).comp hΦ.continuousOn fun v hv => hv)
        fun v hv => hHc _ (hVW hv))
    have hgi : InjOn g (Φ ⁻¹' V) := by
      intro v hv w hw h
      have h1 : H (Φ v) = H (Φ w) :=
        c.injOn (hHc _ (hVW hv)) (hHc _ (hVW hw)) ((coords (k + 1)).injective h)
      exact hΦinj (hinj (hVW hv) (hVW hw) h1)
    have ho := isOpen_image_of_injOn (hV.preimage hΦ) g hgc hgi
    have e : H '' V = c.source ∩ (fun z => coords (k + 1) (c z)) ⁻¹' (g '' (Φ ⁻¹' V)) := by
      ext z
      constructor
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨v, hv⟩ := hΦsurj q
        refine ⟨hHc q (hVW hq), v, show Φ v ∈ V by rw [hv]; exact hq, ?_⟩
        show coords (k + 1) (c (H (Φ v))) = coords (k + 1) (c (H q))
        rw [hv]
      · rintro ⟨hz, v, hv, h⟩
        refine ⟨Φ v, hv, ?_⟩
        exact c.injOn (hHc _ (hVW hv)) hz ((coords (k + 1)).injective h)
    rw [e]
    exact ((coords (k + 1)).continuous.comp_continuousOn c.continuousOn).isOpen_inter_preimage
      c.open_source ho
  let E : PartialEquiv (ℝ × VFC.Rn k) M := hinj.toPartialEquiv H W
  have hEo : IsOpen (H '' W) := hopen W hWo Subset.rfl
  let Fh : PartialHomeomorph (ℝ × VFC.Rn k) M :=
    { toPartialEquiv := E
      open_source := hWo
      open_target := hEo
      continuousOn_toFun := hHcont
      continuousOn_invFun := by
        refine (continuousOn_open_iff hEo).2 fun V hV => ?_
        have e : H '' W ∩ E.symm ⁻¹' V = H '' (W ∩ V) := by
          ext z
          constructor
          · rintro ⟨⟨q, hq, rfl⟩, h⟩
            have hl : E.symm (H q) = q := E.left_inv hq
            rw [mem_preimage, hl] at h
            exact ⟨q, ⟨hq, h⟩, rfl⟩
          · rintro ⟨q, ⟨hq, hqV⟩, rfl⟩
            have hl : E.symm (H q) = q := E.left_inv hq
            exact ⟨⟨q, hq, rfl⟩, by rw [mem_preimage, hl]; exact hqV⟩
        show IsOpen (H '' W ∩ E.symm ⁻¹' V)
        rw [e]
        exact hopen _ (hWo.inter hV) inter_subset_left }
  have hFh : ∀ q ∈ W, Fh.symm (H q) = q := fun q hq => Fh.left_inv hq
  have h0W : ((0 : ℝ), κ ⟨p, le_of_eq hp⟩) ∈ W ∧ H (0, κ ⟨p, le_of_eq hp⟩) = p := by
    have hκp : κ.symm (κ ⟨p, le_of_eq hp⟩) = ⟨p, le_of_eq hp⟩ := κ.left_inv hpκ
    have hpG : p ∈ G := ⟨le_of_eq hp.symm, hpc⟩
    have hyY : κ ⟨p, le_of_eq hp⟩ ∈ Y := by
      refine ⟨κ.map_source hpκ, ?_⟩
      rw [mem_preimage, hκp]
      exact ⟨⟨hpc₁, hpc₂⟩, hpG⟩
    have hfp₁ : f₁ (0, κ ⟨p, le_of_eq hp⟩) = c₁ (ι₁ ⟨p, le_of_eq hp⟩) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · show |(0 : ℝ)| = (c₁ (ι₁ ⟨p, le_of_eq hp⟩)).1.val
        rw [abs_zero, hf0₁ ⟨p, le_of_eq hp⟩ hpc₁]
      · show (c₁ (ι₁ (κ.symm (κ ⟨p, le_of_eq hp⟩)))).2 = _
        rw [hκp]
    have hfp₂ : f₂ (0, κ ⟨p, le_of_eq hp⟩) = c₂ (ι₂ ⟨p, le_of_eq hp⟩) := by
      refine Prod.ext (Subtype.ext ?_) ?_
      · show |(0 : ℝ)| = (c₂ (ι₂ ⟨p, le_of_eq hp⟩)).1.val
        rw [abs_zero, hf0₂ ⟨p, le_of_eq hp⟩ hpc₂]
      · show (c₂ (ι₂ (κ.symm (κ ⟨p, le_of_eq hp⟩)))).2 = _
        rw [hκp]
    have hmem : ((0 : ℝ), κ ⟨p, le_of_eq hp⟩) ∈ W := by
      refine ⟨⟨hyY, ?_⟩, hyY, ?_⟩
      · show f₁ (0, κ ⟨p, le_of_eq hp⟩) ∈ T₁
        rw [hfp₁]
        refine ⟨c₁.map_source hpc₁, ?_⟩
        show (c₁.symm (c₁ (ι₁ ⟨p, le_of_eq hp⟩))).val ∈ G
        rw [c₁.left_inv (show ι₁ ⟨p, le_of_eq hp⟩ ∈ c₁.source from hpc₁)]
        exact hpG
      · show f₂ (0, κ ⟨p, le_of_eq hp⟩) ∈ T₂
        rw [hfp₂]
        refine ⟨c₂.map_source hpc₂, ?_⟩
        show (c₂.symm (c₂ (ι₂ ⟨p, le_of_eq hp⟩))).val ∈ G
        rw [c₂.left_inv (show ι₂ ⟨p, le_of_eq hp⟩ ∈ c₂.source from hpc₂)]
        exact hpG
    refine ⟨hmem, ?_⟩
    rw [hH0 _ hmem rfl]
    show (κ.symm (κ ⟨p, le_of_eq hp⟩)).val = p
    rw [hκp]
  refine ⟨Fh.symm, ⟨_, h0W.1, h0W.2⟩, ?_⟩
  rintro z ⟨q, hq, rfl⟩
  have hFq : Fh.symm (H q) = q := hFh q hq
  change (σ.level (H q) = s ∨ σ.level (H q) = t₁ ∨ σ.level (H q) = t₂) ∧
    (σ.level (H q) = s ↔ (Fh.symm (H q)).1 = 0) ∧
    (σ.level (H q) ≤ t₁ ↔ 0 ≤ (Fh.symm (H q)).1) ∧
    (σ.level (H q) ≤ t₂ ↔ (Fh.symm (H q)).1 ≤ 0)
  rw [hFq]
  rcases lt_trichotomy q.1 0 with h | h | h
  · rw [hlneg q hq h]
    exact ⟨Or.inr (Or.inr rfl), iff_of_false h₂.ne' h.ne, iff_of_false hn21 (not_le.2 h),
      iff_of_true le_rfl h.le⟩
  · rw [hlzero q hq h]
    exact ⟨Or.inl rfl, iff_of_true rfl h, iff_of_true h₁.le h.ge, iff_of_true h₂.le h.le⟩
  · rw [hlpos q hq h]
    exact ⟨Or.inr (Or.inl rfl), iff_of_false h₁.ne' h.ne', iff_of_true le_rfl h.le,
      iff_of_false hn12 (not_le.2 h)⟩

/-- Lemma 6.1.5 (v). -/
theorem two_sided (hσ : IsCellLike σ n) {s : S} (hs : σ.dim s = n - 1) (hsB : s ∉ σ.boundary)
    (hne : (openStratum σ s).Nonempty) :
    ∃ t₁ t₂ : S, t₁ ≠ t₂ ∧ {t : S | s < t} = {t₁, t₂} ∧ TwoSidedCollar σ n s t₁ t₂ := by
  have hne' := hne
  obtain ⟨p, hp⟩ := hne
  replace hp : σ.level p = s := hp
  have hdim : ∀ t, s < t → σ.dim t = n := by
    intro t ht
    have h1 := dim_lt σ n hσ ht hne'
    obtain ⟨z, -, hz⟩ := near_level σ n hσ ht hp isOpen_univ trivial
    have h2 := dim_le σ n hσ ⟨z, hz⟩
    omega
  have hpB : p ∉ boundarySet σ := fun h => hsB (by rw [← hp]; exact h)
  obtain ⟨a, ha, c, hpc⟩ : ∃ a : ℕ, (a : ℤ) = n ∧
      ∃ c : PartialHomeomorph M (VFC.Rn a), p ∈ c.source := by
    rcases hσ.1.2 p with ⟨_, a, ha, c, hpc, _⟩ | ⟨h, _⟩
    · exact ⟨a, ha, c, hpc⟩
    · exact absurd h hpB
  have hup : {x | s ≤ σ.level x} ∈ 𝓝 p := (σ.upper_open s).mem_nhds (le_of_eq hp.symm)
  have hex : ∃ t₁, s < t₁ := by
    by_contra hcon
    push_neg at hcon
    have hC : closedStratum σ s ∈ 𝓝 p := by
      refine Filter.mem_of_superset hup fun z (hz : s ≤ σ.level z) => ?_
      show σ.level z ≤ s
      rcases eq_or_lt_of_le hz with h | h
      · exact h.symm.le
      · exact absurd h (hcon _)
    obtain ⟨k, hk, κ, hpκ⟩ := exists_stratumChart σ n hσ hp
    obtain ⟨U, hUC, hU, hpU⟩ := mem_nhds_iff.1 hC
    haveI : Nonempty ↥U := ⟨⟨p, hpU⟩⟩
    let j : PartialHomeomorph ↥U M := hU.isOpenEmbedding_subtypeVal.toPartialHomeomorph Subtype.val
    let ι : ↥U → ↥(closedStratum σ s) := fun z => ⟨z.val, hUC z.property⟩
    have hι : Continuous ι := continuous_subtype_val.subtype_mk _
    have hcont : ContinuousOn (fun x => coords k (κ (ι x))) (ι ⁻¹' κ.source) :=
      (coords k).continuous.comp_continuousOn
        (κ.continuousOn.comp hι.continuousOn fun x hx => hx)
    have hinj : InjOn (fun x => coords k (κ (ι x))) (ι ⁻¹' κ.source) := fun x hx y hy h =>
      Subtype.ext (congrArg (fun w : ↥(closedStratum σ s) => w.val)
        (κ.injOn hx hy ((coords k).injective h)))
    have : a ≤ k := chart_dim (j.trans c) (p := ⟨p, hpU⟩) ⟨trivial, hpc⟩
      (κ.open_source.preimage hι) hpκ _ hcont hinj
    omega
  obtain ⟨t₁, h₁⟩ := hex
  have hex₂ : ∃ t₂, s < t₂ ∧ t₁ ≠ t₂ := by
    by_contra hcon
    push_neg at hcon
    have hC : closedStratum σ t₁ ∈ 𝓝 p := by
      refine Filter.mem_of_superset hup fun z (hz : s ≤ σ.level z) => ?_
      show σ.level z ≤ t₁
      rcases eq_or_lt_of_le hz with h | h
      · rw [← h]; exact h₁.le
      · exact (hcon _ h).symm.le
    obtain ⟨m, hm, d, hpd, hd⟩ := exists_faceChart σ n hσ h₁ hp
    have h1 := hdim t₁ h₁
    have ea : a = m + 1 := by omega
    subst ea
    obtain ⟨T, hT, hpT, hsub⟩ := open_of_nhds c hpc hC (fun x => halfCoord m (d x))
      d.open_source hpd ((continuous_halfCoord m).comp_continuousOn d.continuousOn)
      (fun x hx y hy h => d.injOn hx hy (halfCoord_injective m h))
    refine open_pos hT 0 (fun y hy => ?_) hpT ?_
    · obtain ⟨x, -, rfl⟩ := hsub hy
      exact (d x).1.property
    · show (d ⟨p, mem_of_mem_nhds hC⟩).1.val = 0
      exact (hd _ hpd).1 (show σ.level p < t₁ by rw [hp]; exact h₁)
  obtain ⟨t₂, h₂, h12⟩ := hex₂
  have collar := fun (q : M) (hq : σ.level q = s) =>
    exists_collar σ n hσ h₁ h₂ h12 hs hsB (hdim t₁ h₁) (hdim t₂ h₂) hq
  refine ⟨t₁, t₂, h12, ?_, ?_⟩
  · ext u
    constructor
    · intro (hu : s < u)
      obtain ⟨m, _, e, hpe, he⟩ := collar p hp
      obtain ⟨z, hz, hzu⟩ := near_level σ n hσ hu hp e.open_source hpe
      rcases (he z hz).1 with h | h | h <;> rw [hzu] at h
      · exact absurd h hu.ne'
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl)
      · exact h₁
      · exact h₂
  · intro q hq
    obtain ⟨m, hm, e, hqe, he⟩ := collar q hq
    exact ⟨m, hm, e, hqe, fun z hz => (he z hz).2⟩

/-- The cell-like conjuncts of Pardon Def. 6.1.2 and Lemma 6.1.5. -/
theorem cellLike_all : ∀ {M S : Type} [TopologicalSpace M] [PartialOrder S]
    (σ : Stratification M S) (n : ℤ),
    CellLikeBoundaryStatement σ n ∧ CellLikeLocalPropertiesStatement (σ := σ) (n := n) ∧
    ∀ s : S, CellLikeRestrictClosedStatement σ n s :=
  fun σ n => ⟨fun h => cellLike_restrictBoundary σ n h,
    fun h => ⟨fun _ hs => dim_le σ n h hs, fun _ hs => isOpen_top σ n h hs,
      fun _ hs hsB hne => unique_above σ n h hs hsB hne,
      fun _ hs hsB hne => two_sided σ n h hs hsB hne⟩,
    fun s h => cellLike_restrictClosed σ n s h⟩

end ImplicitAtlas.Impl.Full.XP.Completion.VirtualCycle.Strata

end
