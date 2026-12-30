import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Genus0Tree
import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
# Cross-Ratio Injectivity on Genus-0 Pointed Deligne–Mumford Space

For every `n ≥ 3`, the tuple of 3-mark stabilization evaluations
`crossRatioTuple n : DM.PointedClasses 0 n → (MarkTriple n → AN.RiemannSphere) × (MarkTriple n × Fin n → AN.RiemannSphere)`
sending `[M, z]` to `((t ↦ threeMarkMap M t z), ((t, l) ↦ threeMarkMap M t (M.mark l)))`
is **injective** on `DM.PointedClasses 0 n`.

This is proved purely from `Genus0Tree` (the dual tree and `side` cuts) and
`StableComponents.noUnstableRational_of_isStable` (every component has `≥ 3` special points).
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.DM.Impl.UniversalProjection.SphereRigidity

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique

/-- An ordered triple of pairwise distinct marking indices in `Fin n`. -/
abbrev MarkTriple (n : ℕ) :=
  {t : Fin n × Fin n × Fin n // t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2}

/-- Evaluation of `threeMarkMap` for a `MarkTriple n`. -/
def tripleMap {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) : M.curve.C → AN.RiemannSphere :=
  threeMarkMap M t.2.1 t.2.2.1 t.2.2.2

/-- The median component of a `MarkTriple n`. -/
def tripleMedian {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) :
    ConnectedComponents M.curve.N :=
  markMedian M t.1.1 t.1.2.1 t.1.2.2

/-- The normalized sphere chart on the median component of `t`. -/
def tripleChart {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) :
    (⟨compSet M.curve (tripleMedian M t), (isClopen_compSet M.curve _).2⟩ :
      TopologicalSpace.Opens M.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
  medianChart M t.2.1 t.2.2.1 t.2.2.2

/-- Evaluation of `tripleMap` on a mark via `tripleChart` and `specialPointOn`. -/
lemma tripleMap_mark_eq {n : ℕ} (M : MarkedCurve 0 n) (t : MarkTriple n) (m : Fin n) :
    tripleMap M t (M.mark m) =
      tripleChart M t
        ⟨specialPointOn (by simpa using M.genus_eq) (tripleMedian M t)
          (smoothLift (M.mark_not_mem_nodes m)),
          specialPointOn_mk (by simpa using M.genus_eq) _ _⟩ := by
  unfold tripleMap
  have h := threeMarkMap_comp_ν M t.2.1 t.2.2.1 t.2.2.2 (smoothLift (M.mark_not_mem_nodes m))
  rw [smoothLift_ν] at h
  exact h

/-- Descended cross-ratio of a point `[M, z] ∈ PointedClasses 0 n` with respect to triple `t`. -/
def crossRatioPt (n : ℕ) (t : MarkTriple n) : DM.PointedClasses 0 n → AN.RiemannSphere :=
  Quotient.lift (fun p => tripleMap p.1.val t p.2) fun p q hpq => by
    obtain ⟨f, hf, hm, hfz⟩ := hpq
    obtain ⟨e, he⟩ := (DM.iso_mem_iff).1 hf
    have h1 : tripleMap q.1.val t (e.hom p.2) = tripleMap p.1.val t p.2 :=
      threeMarkMap_iso_invariant e t.2.1 t.2.2.1 t.2.2.2 p.2
    have h2 : e.hom p.2 = q.2 := by
      have : f p.2 = q.2 := hfz
      rwa [← he] at this
    rw [h2] at h1
    exact h1.symm

/-- Descended cross-ratio of mark `l` on `[M] ∈ StableClasses 0 n` with respect to triple `t`. -/
def crossRatioMark (n : ℕ) (t : MarkTriple n) (l : Fin n) : DM.StableClasses 0 n → AN.RiemannSphere :=
  Quotient.lift (fun M => tripleMap M.val t (M.val.mark l)) fun M₁ M₂ hM => by
    obtain ⟨f, hf, hm⟩ := hM
    obtain ⟨e, he⟩ := (DM.iso_mem_iff).1 hf
    have h1 : tripleMap M₂.val t (e.hom (M₁.val.mark l)) = tripleMap M₁.val t (M₁.val.mark l) :=
      threeMarkMap_iso_invariant e t.2.1 t.2.2.1 t.2.2.2 (M₁.val.mark l)
    rw [e.hom_mark l] at h1
    exact h1.symm

/-- Combined cross-ratio evaluation map on `DM.PointedClasses 0 n`. -/
def crossRatioTuple (n : ℕ) (p : DM.PointedClasses 0 n) :
    (MarkTriple n → AN.RiemannSphere) × (MarkTriple n × Fin n → AN.RiemannSphere) :=
  (fun t => crossRatioPt n t p,
   fun q => crossRatioMark n q.1 q.2 (DM.UniversalCurve.coarseProjQuot (DM.markedRelation 0 n) p))

lemma crossRatioTuple_mk {n : ℕ} (M : DM.StableMarked 0 n) (z : M.val.curve.C) :
    crossRatioTuple n (Quotient.mk (DM.UniversalCurve.setoid (DM.markedRelation 0 n)) ⟨M, z⟩) =
      (fun t => tripleMap M.val t z, fun q => tripleMap M.val q.1 (M.val.mark q.2)) := rfl

/-! ### Section 1: Stability consequences on genus-0 dual trees -/

lemma specialOn_finite_and_three_le {n : ℕ} (M : DM.StableMarked 0 n)
    (K : ConnectedComponents M.val.curve.N) :
    (DM.specialOn M.val K).Finite ∧ 3 ≤ (DM.specialOn M.val K).ncard := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  have hfin : (DM.specialOn M.val K).Finite := by
    have hsub : DM.specialOn M.val K ⊆
        M.val.curve.branchPoints ∪ (Set.range fun i : Fin n => smoothLift (M.val.mark_not_mem_nodes i)) := by
      intro x hx
      rcases hx.2 with hbr | ⟨i, hi⟩
      · exact Or.inl hbr
      · exact Or.inr ⟨i, (smoothLift_unique (M.val.mark_not_mem_nodes i) hi.symm).symm⟩
    exact (M.val.curve.branchPoints_finite.union (Set.finite_range _)).subset hsub
  have hnot := noUnstableRational_of_isStable 0 n M.val M.property K
  refine ⟨hfin, ?_⟩
  by_contra hlt
  exact hnot ⟨genus0_componentGenus_eq_zero hgen K, hfin, by omega⟩

/-- Every half-tree `side hgen ha` of a stable genus-0 curve contains at least two distinct marks. -/
lemma exists_two_marks_in_side {n : ℕ} (M : DM.StableMarked 0 n)
    {a : M.val.curve.N} (ha : a ∈ M.val.curve.branchPoints) :
    ∃ l₁ l₂ : Fin n, l₁ ≠ l₂ ∧
      ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₁)) ∈
        side (by simpa using M.val.genus_eq) ha ∧
      ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₂)) ∈
        side (by simpa using M.val.genus_eq) ha := by
  classical
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  haveI : Finite (ConnectedComponents M.val.curve.N) := finite_connectedComponents_N M.val.curve
  -- Find a leaf branch `b` whose half-tree `side hb ⊆ side ha` has minimum cardinality!
  let B : Set M.val.curve.N :=
    {b | ∃ hb : b ∈ M.val.curve.branchPoints, side hgen hb ⊆ side hgen ha}
  have hBne : B.Nonempty := ⟨a, ha, Set.Subset.rfl⟩
  have hBfin : B.Finite := M.val.curve.branchPoints_finite.subset fun _ hb => hb.1
  let f : M.val.curve.N → ℕ := fun b =>
    if hb : b ∈ M.val.curve.branchPoints then (side hgen hb).ncard else 0
  obtain ⟨b, hb_fin, hb_min⟩ := hBfin.toFinset.exists_min_image f (hBfin.toFinset_nonempty.2 hBne)
  obtain ⟨hb_br, hb_sub⟩ := hBfin.mem_toFinset.1 hb_fin
  set K := ConnectedComponents.mk (M.val.curve.partner b)
  have hK_in : K ∈ side hgen ha := hb_sub (side_spec hgen hb_br).2.1
  -- Every branch point on `K` must equal `partner b`, otherwise `side hc ⊂ side hb ⊆ side ha`
  -- has strictly smaller cardinality!
  have honly_pb : ∀ x ∈ M.val.curve.branchPoints, ConnectedComponents.mk x = K →
      x = M.val.curve.partner b := by
    intro x hx hxK
    by_contra hne
    have hss := side_ssubset_of_adjacent hgen hb_br hx hxK hne
    have hlt : (side hgen hx).ncard < (side hgen hb_br).ncard :=
      Set.ncard_lt_ncard hss (Set.toFinite _)
    have hle := hb_min x (hBfin.mem_toFinset.2 ⟨hx, hss.1.trans hb_sub⟩)
    simp only [f, dif_pos hx, dif_pos hb_br] at hle
    omega
  -- Now `specialOn M.val K` has ≥ 3 elements, and at most ONE of them (`partner b`) is a branch point,
  -- so `specialOn M.val K \ {partner b}` has ≥ 2 elements, both of which must be lifts of marks!
  obtain ⟨hfin, h3⟩ := specialOn_finite_and_three_le M K
  have hcard_diff : 2 ≤ (DM.specialOn M.val K \ {M.val.curve.partner b}).ncard := by
    have hsub : DM.specialOn M.val K ⊆
        insert (M.val.curve.partner b) (DM.specialOn M.val K \ {M.val.curve.partner b}) := by
      intro x hx
      by_cases hxb : x = M.val.curve.partner b
      · exact Or.inl hxb
      · exact Or.inr ⟨hx, hxb⟩
    have hfin_diff : (DM.specialOn M.val K \ {M.val.curve.partner b}).Finite := hfin.diff
    have hle1 := Set.ncard_le_ncard hsub (hfin_diff.insert _)
    have hle2 := Set.ncard_insert_le (M.val.curve.partner b) (DM.specialOn M.val K \ {M.val.curve.partner b})
    omega
  have h1lt : 1 < (DM.specialOn M.val K \ {M.val.curve.partner b}).ncard := by omega
  obtain ⟨x₁, hx₁, x₂, hx₂, hx12⟩ := (Set.one_lt_ncard hfin.diff).1 h1lt
  have hmark_of : ∀ x ∈ DM.specialOn M.val K \ {M.val.curve.partner b},
      ∃ l : Fin n, x = smoothLift (M.val.mark_not_mem_nodes l) := by
    intro x ⟨⟨hxK, hxsp⟩, hne⟩
    rcases hxsp with hbr | ⟨l, hl⟩
    · exact absurd (honly_pb x hbr hxK) hne
    · exact ⟨l, smoothLift_unique (M.val.mark_not_mem_nodes l) hl.symm⟩
  obtain ⟨l₁, hl₁_eq⟩ := hmark_of x₁ hx₁
  obtain ⟨l₂, hl₂_eq⟩ := hmark_of x₂ hx₂
  refine ⟨l₁, l₂, fun h => hx12 (hl₁_eq.trans ((by subst h; rfl : smoothLift (M.val.mark_not_mem_nodes l₁) = _).trans hl₂_eq.symm)), ?_, ?_⟩
  · have hx1K : ConnectedComponents.mk x₁ = K := hx₁.1.1
    rw [← hl₁_eq, hx1K]; exact hK_in
  · have hx2K : ConnectedComponents.mk x₂ = K := hx₂.1.1
    rw [← hl₂_eq, hx2K]; exact hK_in

/-- Every component `K` of a stable genus-0 curve is the median component of some `MarkTriple n`. -/
lemma exists_triple_with_median {n : ℕ} (M : DM.StableMarked 0 n)
    (K : ConnectedComponents M.val.curve.N) :
    ∃ t : MarkTriple n, tripleMedian M.val t = K := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  obtain ⟨hfin, h3⟩ := specialOn_finite_and_three_le M K
  have h2lt : 2 < (DM.specialOn M.val K).ncard := by omega
  obtain ⟨q₁, hq₁, q₂, hq₂, q₃, hq₃, h12, h13, h23⟩ := (Set.two_lt_ncard hfin).1 h2lt
  -- For each special point `q ∈ specialOn M.val K`, pick a mark `m` with `specialPointOn hgen K (lift m) = q`.
  have hpick : ∀ q ∈ DM.specialOn M.val K,
      ∃ m : Fin n, specialPointOn hgen K (smoothLift (M.val.mark_not_mem_nodes m)) = q := by
    intro q ⟨hqK, hqsp⟩
    rcases hqsp with hbr | ⟨m, hm⟩
    · obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hbr
      refine ⟨m, ?_⟩
      have hm_ne : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ≠ K := by
        intro heq
        rw [← hqK] at heq
        exact (side_spec hgen hbr).1 (heq ▸ hm_in)
      rw [specialPointOn_of_ne hgen hm_ne]
      exact (dir_unique hgen (Ne.symm hm_ne) hbr hqK hm_in).symm
    · refine ⟨m, ?_⟩
      have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
        (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
      rw [hqm, specialPointOn_of_eq hgen hqK]
  obtain ⟨m₁, hm₁⟩ := hpick q₁ hq₁
  obtain ⟨m₂, hm₂⟩ := hpick q₂ hq₂
  obtain ⟨m₃, hm₃⟩ := hpick q₃ hq₃
  have hm12 : m₁ ≠ m₂ := fun h => h12 (by rw [← hm₁, ← hm₂, h])
  have hm23 : m₂ ≠ m₃ := fun h => h23 (by rw [← hm₂, ← hm₃, h])
  have hm13 : m₁ ≠ m₃ := fun h => h13 (by rw [← hm₁, ← hm₃, h])
  refine ⟨⟨(m₁, m₂, m₃), hm12, hm23, hm13⟩, ?_⟩
  refine (medianComp_unique hgen _ _ _ K fun a ha haK h2 => ?_).symm
  -- If `mk (lift m_r) ∈ side ha`, then `specialPointOn hgen K (lift m_r) = a`!
  have hmem_eq : ∀ m : Fin n,
      ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen ha →
      specialPointOn hgen K (smoothLift (M.val.mark_not_mem_nodes m)) = a := by
    intro m hm
    have hne : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ≠ K := fun h =>
      (side_spec hgen ha).1 (haK ▸ h ▸ hm)
    rw [specialPointOn_of_ne hgen hne]
    exact (dir_unique hgen (Ne.symm hne) ha haK hm).symm
  rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h12 (hm₁.symm.trans ((hmem_eq m₁ h1).trans (hmem_eq m₂ h2).symm) |>.trans hm₂)
  · exact h23 (hm₂.symm.trans ((hmem_eq m₂ h1).trans (hmem_eq m₃ h2).symm) |>.trans hm₃)
  · exact h13 (hm₁.symm.trans ((hmem_eq m₁ h1).trans (hmem_eq m₃ h2).symm) |>.trans hm₃)

/-! ### Section 2: Characterizing dual-tree relations purely from `tripleMap` on marks -/

/-- Two triples `t, t'` have the same median component iff the three marks of `t'` have
pairwise distinct images under `tripleMap M t`. -/
lemma tripleMedian_eq_iff {n : ℕ} (M : DM.StableMarked 0 n) (t t' : MarkTriple n) :
    tripleMedian M.val t' = tripleMedian M.val t ↔
      tripleMap M.val t (M.val.mark t'.1.1) ≠ tripleMap M.val t (M.val.mark t'.1.2.1) ∧
      tripleMap M.val t (M.val.mark t'.1.2.1) ≠ tripleMap M.val t (M.val.mark t'.1.2.2) ∧
      tripleMap M.val t (M.val.mark t'.1.1) ≠ tripleMap M.val t (M.val.mark t'.1.2.2) := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  set K := tripleMedian M.val t
  constructor
  · intro heq
    have hdist := median_specialPoints_distinct M.val t'.2.1 t'.2.2.1 t'.2.2.2
    rw [tripleMap_mark_eq, tripleMap_mark_eq, tripleMap_mark_eq]
    have hK' : medianComp hgen
        (ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes t'.1.1)))
        (ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes t'.1.2.1)))
        (ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes t'.1.2.2))) = K := heq
    refine ⟨?_, ?_, ?_⟩
    · intro h
      have hsp := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective h)
      exact hdist.1 (by dsimp only at hsp ⊢; rw [hK']; exact hsp)
    · intro h
      have hsp := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective h)
      exact hdist.2.1 (by dsimp only at hsp ⊢; rw [hK']; exact hsp)
    · intro h
      have hsp := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective h)
      exact hdist.2.2 (by dsimp only at hsp ⊢; rw [hK']; exact hsp)
  · rintro ⟨h12, h23, h13⟩
    refine (medianComp_unique hgen _ _ _ K fun a ha haK h2 => ?_).symm
    have hval_a : ∀ m : Fin n,
        ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen ha →
        tripleMap M.val t (M.val.mark m) = tripleChart M.val t ⟨a, haK⟩ := by
      intro m hm
      rw [tripleMap_mark_eq]
      congr 1; apply Subtype.ext; dsimp only
      have hne : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ≠ K := fun h =>
        (side_spec hgen ha).1 (by rw [haK]; rwa [h] at hm)
      rw [specialPointOn_of_ne hgen hne]
      exact (dir_unique hgen (Ne.symm hne) ha haK hm).symm
    rcases h2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h12 ((hval_a _ h1).trans (hval_a _ h2).symm)
    · exact h23 ((hval_a _ h1).trans (hval_a _ h2).symm)
    · exact h13 ((hval_a _ h1).trans (hval_a _ h2).symm)

/-- A mark `l` sits directly on component `K = tripleMedian M t` iff no other mark `l' ≠ l` has
the same `tripleMap M t`-value as `l`. -/
lemma mark_on_median_iff {n : ℕ} (M : DM.StableMarked 0 n) (t : MarkTriple n) (l : Fin n) :
    ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) = tripleMedian M.val t ↔
      ∀ l' : Fin n, l' ≠ l →
        tripleMap M.val t (M.val.mark l') ≠ tripleMap M.val t (M.val.mark l) := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  set K := tripleMedian M.val t
  constructor
  · intro hl l' hne heq
    rw [tripleMap_mark_eq, tripleMap_mark_eq] at heq
    have hsp := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
    dsimp only at hsp
    rw [specialPointOn_of_eq hgen hl] at hsp
    by_cases hl' : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l')) = K
    · rw [specialPointOn_of_eq hgen hl'] at hsp
      exact hne (M.val.legal.1 ((smoothLift_ν _).symm.trans
        ((congrArg M.val.curve.ν hsp).trans (smoothLift_ν _))))
    · rw [specialPointOn_of_ne hgen hl'] at hsp
      have hbr : smoothLift (M.val.mark_not_mem_nodes l) ∈ M.val.curve.branchPoints :=
        hsp ▸ dir_mem_branchPoints hgen (Ne.symm hl')
      obtain ⟨b, hne', hν⟩ := hbr
      exact M.val.mark_not_mem_nodes l
        ⟨smoothLift (M.val.mark_not_mem_nodes l), b, hne', smoothLift_ν _, hν.symm.trans (smoothLift_ν _)⟩
  · intro huniq
    by_contra hne
    set a := dir hgen (Ne.symm hne)
    have ha := dir_mem_branchPoints hgen (Ne.symm hne)
    have haK : ConnectedComponents.mk a = K := dir_mk hgen (Ne.symm hne)
    obtain ⟨l₁, l₂, hl12, hl1_in, hl2_in⟩ := exists_two_marks_in_side M ha
    have hpick : ∃ l' : Fin n, l' ≠ l ∧
        ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l')) ∈ side hgen ha := by
      by_cases h1 : l₁ = l
      · exact ⟨l₂, fun h => hl12 (h1.trans h.symm), hl2_in⟩
      · exact ⟨l₁, h1, hl1_in⟩
    obtain ⟨l', hl'ne, hl'_in⟩ := hpick
    apply huniq l' hl'ne
    rw [tripleMap_mark_eq, tripleMap_mark_eq]
    congr 1; apply Subtype.ext; dsimp only
    have hl'_neK : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l')) ≠ K := fun h =>
      (side_spec hgen ha).1 (by rw [haK]; rwa [h] at hl'_in)
    rw [specialPointOn_of_ne hgen hl'_neK, specialPointOn_of_ne hgen hne]
    exact (dir_unique hgen (Ne.symm hl'_neK) ha haK hl'_in).symm

/-- For a branch point `a` on `K = tripleMedian M t`, the set of marks `l` mapping under
`tripleMap M t` to `tripleChart M t ⟨a, haK⟩` is exactly the set of marks in `side hgen ha`. -/
lemma mark_maps_to_branch_iff {n : ℕ} (M : DM.StableMarked 0 n) (t : MarkTriple n)
    {a : M.val.curve.N} (ha : a ∈ M.val.curve.branchPoints)
    (haK : ConnectedComponents.mk a = tripleMedian M.val t) (l : Fin n) :
    tripleMap M.val t (M.val.mark l) = tripleChart M.val t ⟨a, haK⟩ ↔
      ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ∈
        side (by simpa using M.val.genus_eq) ha := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  set K := tripleMedian M.val t
  rw [tripleMap_mark_eq]
  constructor
  · intro heq
    have hsp := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
    dsimp only at hsp
    by_cases hlK : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) = K
    · rw [specialPointOn_of_eq hgen hlK] at hsp
      obtain ⟨b, hne, hν⟩ := ha
      exact False.elim (M.val.mark_not_mem_nodes l
        ⟨a, b, hne, hsp ▸ smoothLift_ν _, hν.symm.trans (hsp ▸ smoothLift_ν _)⟩)
    · rw [specialPointOn_of_ne hgen hlK] at hsp
      have := mem_side_dir hgen (Ne.symm hlK)
      convert this using 2
      exact hsp.symm
  · intro hmem
    congr 1; apply Subtype.ext; dsimp only
    have hlK : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ≠ K := fun h =>
      (side_spec hgen ha).1 (by rw [haK]; rwa [h] at hmem)
    rw [specialPointOn_of_ne hgen hlK]
    exact (dir_unique hgen (Ne.symm hlK) ha haK hmem).symm

/-- Two points `a ∈ K₁ = tripleMedian M t₁` and `b ∈ K₂ = tripleMedian M t₂` are paired branches
of a node iff `K₁ ≠ K₂` and their mark-fibres under `tripleMap M t₁` and `tripleMap M t₂` are
nonempty complements of each other in `Fin n`! -/
lemma paired_iff_mark_fibres_compl {n : ℕ} (M : DM.StableMarked 0 n) (t₁ t₂ : MarkTriple n)
    (a : (⟨compSet M.val.curve (tripleMedian M.val t₁), (isClopen_compSet M.val.curve _).2⟩ :
      TopologicalSpace.Opens M.val.curve.N))
    (b : (⟨compSet M.val.curve (tripleMedian M.val t₂), (isClopen_compSet M.val.curve _).2⟩ :
      TopologicalSpace.Opens M.val.curve.N)) :
    M.val.curve.Paired a.1 b.1 ↔
      tripleMedian M.val t₁ ≠ tripleMedian M.val t₂ ∧
      (∃ l₁ l₂ : Fin n, l₁ ≠ l₂ ∧
        tripleMap M.val t₁ (M.val.mark l₁) = tripleChart M.val t₁ a ∧
        tripleMap M.val t₁ (M.val.mark l₂) = tripleChart M.val t₁ a) ∧
      (∃ l₁ l₂ : Fin n, l₁ ≠ l₂ ∧
        tripleMap M.val t₂ (M.val.mark l₁) = tripleChart M.val t₂ b ∧
        tripleMap M.val t₂ (M.val.mark l₂) = tripleChart M.val t₂ b) ∧
      ∀ l : Fin n,
        (tripleMap M.val t₁ (M.val.mark l) = tripleChart M.val t₁ a) ↔
          (tripleMap M.val t₂ (M.val.mark l) ≠ tripleChart M.val t₂ b) := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  constructor
  · intro hpair
    have ha : a.1 ∈ M.val.curve.branchPoints := ⟨b.1, hpair⟩
    have hb : b.1 ∈ M.val.curve.branchPoints := ⟨a.1, hpair.symm⟩
    have hpa : M.val.curve.partner a.1 = b.1 := M.val.curve.partner_eq hpair
    have hKne : tripleMedian M.val t₁ ≠ tripleMedian M.val t₂ := by
      have hne0 := genus0_no_self_loop hgen ha
      rw [hpa] at hne0
      have haK : ConnectedComponents.mk a.1 = tripleMedian M.val t₁ := a.2
      have hbK : ConnectedComponents.mk b.1 = tripleMedian M.val t₂ := b.2
      rwa [haK, hbK] at hne0
    obtain ⟨l₁, l₂, hl12, hl1, hl2⟩ := exists_two_marks_in_side M ha
    obtain ⟨r₁, r₂, hr12, hr1, hr2⟩ := exists_two_marks_in_side M hb
    refine ⟨hKne,
      ⟨l₁, l₂, hl12, (mark_maps_to_branch_iff M t₁ ha a.2 l₁).2 hl1,
        (mark_maps_to_branch_iff M t₁ ha a.2 l₂).2 hl2⟩,
      ⟨r₁, r₂, hr12, (mark_maps_to_branch_iff M t₂ hb b.2 r₁).2 hr1,
        (mark_maps_to_branch_iff M t₂ hb b.2 r₂).2 hr2⟩,
      fun l => ?_⟩
    have hma := mark_maps_to_branch_iff M t₁ ha a.2 l
    have hmb := mark_maps_to_branch_iff M t₂ hb b.2 l
    rw [show (a : _) = ⟨a.1, a.2⟩ from rfl, show (b : _) = ⟨b.1, b.2⟩ from rfl, ne_eq, hma, hmb]
    have hsp : side hgen hb = (side hgen ha)ᶜ := by
      have hcongr : ∀ x (hx : x ∈ M.val.curve.branchPoints), x = b.1 →
          side hgen hx = side hgen hb := by rintro _ _ rfl; rfl
      exact (hcongr _ (partner_mem_branchPoints ha) hpa).symm.trans (side_partner hgen ha)
    rw [hsp]
    simp only [Set.mem_compl_iff, not_not]
  · rintro ⟨hKne, ⟨l₁, l₂, hl12, hl1, hl2⟩, ⟨r₁, r₂, hr12, hr1, hr2⟩, hcompl⟩
    have ha_br : a.1 ∈ M.val.curve.branchPoints := by
      have hs1 := congrArg Subtype.val ((tripleChart M.val t₁).toEquiv.injective
        ((tripleMap_mark_eq M.val t₁ l₁).symm.trans hl1))
      have hs2 := congrArg Subtype.val ((tripleChart M.val t₁).toEquiv.injective
        ((tripleMap_mark_eq M.val t₁ l₂).symm.trans hl2))
      dsimp only at hs1 hs2
      by_cases h1 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₁)) = tripleMedian M.val t₁
      · rw [specialPointOn_of_eq hgen h1] at hs1
        by_cases h2 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l₂)) = tripleMedian M.val t₁
        · rw [specialPointOn_of_eq hgen h2] at hs2
          exact False.elim (hl12 (M.val.legal.1 ((smoothLift_ν _).symm.trans
            ((congrArg M.val.curve.ν (hs1.trans hs2.symm)).trans (smoothLift_ν _)))))
        · rw [specialPointOn_of_ne hgen h2] at hs2
          exact hs2 ▸ dir_mem_branchPoints hgen (Ne.symm h2)
      · rw [specialPointOn_of_ne hgen h1] at hs1
        exact hs1 ▸ dir_mem_branchPoints hgen (Ne.symm h1)
    have hb_br : b.1 ∈ M.val.curve.branchPoints := by
      have hs1 := congrArg Subtype.val ((tripleChart M.val t₂).toEquiv.injective
        ((tripleMap_mark_eq M.val t₂ r₁).symm.trans hr1))
      have hs2 := congrArg Subtype.val ((tripleChart M.val t₂).toEquiv.injective
        ((tripleMap_mark_eq M.val t₂ r₂).symm.trans hr2))
      dsimp only at hs1 hs2
      by_cases h1 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes r₁)) = tripleMedian M.val t₂
      · rw [specialPointOn_of_eq hgen h1] at hs1
        by_cases h2 : ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes r₂)) = tripleMedian M.val t₂
        · rw [specialPointOn_of_eq hgen h2] at hs2
          exact False.elim (hr12 (M.val.legal.1 ((smoothLift_ν _).symm.trans
            ((congrArg M.val.curve.ν (hs1.trans hs2.symm)).trans (smoothLift_ν _)))))
        · rw [specialPointOn_of_ne hgen h2] at hs2
          exact hs2 ▸ dir_mem_branchPoints hgen (Ne.symm h2)
      · rw [specialPointOn_of_ne hgen h1] at hs1
        exact hs1 ▸ dir_mem_branchPoints hgen (Ne.symm h1)
    have hside_compl : ∀ l : Fin n,
        ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ∈ side hgen ha_br ↔
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes l)) ∉ side hgen hb_br := by
      intro l
      rw [← mark_maps_to_branch_iff M t₁ ha_br a.2 l, ← mark_maps_to_branch_iff M t₂ hb_br b.2 l]
      exact hcompl l
    -- Therefore `side ha = (side hb)ᶜ`!
    -- Proof: any component `K` in `side ha ∩ side hb` or `(side ha)ᶜ ∩ (side hb)ᶜ`?
    -- Wait: check `side ha ∩ side hb = ∅` and `side ha ∪ side hb = univ`!
    -- Actually, check directly: `partner a.1` must equal `b.1`!
    suffices hpa : M.val.curve.partner a.1 = b.1 by
      rw [← hpa]; exact M.val.curve.paired_partner ha_br
    -- First show `side hgen ha` and `side hgen hb` are disjoint!
    have hdisj : Disjoint (side hgen ha_br) (side hgen hb_br) := by
      by_contra hnot
      rw [Set.not_disjoint_iff] at hnot
      obtain ⟨K, hKa, hKb⟩ := hnot
      by_cases hba : ConnectedComponents.mk b.1 ∈ side hgen ha_br
      · by_cases hab : ConnectedComponents.mk a.1 ∈ side hgen hb_br
        · by_cases hpa_b : ConnectedComponents.mk (M.val.curve.partner a.1) ∈ side hgen hb_br
          · set K₀ := ConnectedComponents.mk (M.val.curve.partner a.1)
            have hK0_ne_b : K₀ ≠ ConnectedComponents.mk b.1 := fun h => (side_spec hgen hb_br).1 (h ▸ hpa_b)
            obtain ⟨hfin0, h30⟩ := specialOn_finite_and_three_le M K₀
            let bad : Set M.val.curve.N := {M.val.curve.partner a.1, dir hgen hK0_ne_b}
            have hbad_le : bad.ncard ≤ 2 :=
              (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
            have hex_q : ∃ q ∈ DM.specialOn M.val K₀, q ∉ bad := by
              by_contra hall
              push_neg at hall
              have hle := Set.ncard_le_ncard hall (Set.toFinite bad)
              omega
            obtain ⟨q, ⟨hqK, hqsp⟩, hqnot⟩ := hex_q
            have hq_ne_pa : q ≠ M.val.curve.partner a.1 := fun h => hqnot (Or.inl h)
            have hq_ne_d : q ≠ dir hgen hK0_ne_b := fun h => hqnot (Or.inr h)
            have hm_both : ∃ m : Fin n,
                ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen ha_br ∧
                ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∈ side hgen hb_br := by
              rcases hqsp with hq_br | ⟨m, hm⟩
              · obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hq_br
                refine ⟨m, ?_, ?_⟩
                · exact (side_ssubset_of_adjacent hgen ha_br hq_br hqK hq_ne_pa).1 hm_in
                · have hdisj_qd := side_disjoint_of_same_comp hgen hq_br
                    (dir_mem_branchPoints hgen hK0_ne_b) (hqK.trans (dir_mk hgen hK0_ne_b).symm) hq_ne_d
                  have hmb_not_q : ConnectedComponents.mk b.1 ∉ side hgen hq_br := fun h =>
                    Set.disjoint_left.1 hdisj_qd h (mem_side_dir hgen hK0_ne_b)
                  exact (side_ssubset_of_mem_of_not_mem hgen hb_br hq_br (hqK ▸ hpa_b) hmb_not_q).1 hm_in
              · refine ⟨m, ?_, ?_⟩
                · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
                    (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
                  rw [hqm, hqK]; exact (side_spec hgen ha_br).2.1
                · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
                    (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
                  rw [hqm, hqK]; exact hpa_b
            obtain ⟨m, hma, hmb⟩ := hm_both
            exact ((hside_compl m).1 hma) hmb
          · have ha_eq : a.1 = M.val.curve.partner b.1 :=
              (side_spec hgen hb_br).2.2 a.1 ha_br hab hpa_b
            have hside_eq : side hgen ha_br = (side hgen hb_br)ᶜ := by
              have hcongr : ∀ x (hx : x ∈ M.val.curve.branchPoints), x = a.1 →
                  side hgen hx = side hgen ha_br := by rintro _ _ rfl; rfl
              exact (hcongr _ (partner_mem_branchPoints hb_br) ha_eq.symm).symm.trans
                (side_partner hgen hb_br)
            rw [hside_eq] at hKa
            exact hKa hKb
        · -- Case 1: `mk b ∈ side ha` and `mk a ∉ side hb` ⇒ `side hb ⊂ side ha`.
          have hsub := (side_ssubset_of_mem_of_not_mem hgen ha_br hb_br hba hab).1
          obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hb_br
          exact ((hside_compl m).1 (hsub hm_in)) hm_in
      · by_cases hab : ConnectedComponents.mk a.1 ∈ side hgen hb_br
        · -- Case 2: `mk a ∈ side hb` and `mk b ∉ side ha` ⇒ `side ha ⊂ side hb`.
          have hsub := (side_ssubset_of_mem_of_not_mem hgen hb_br ha_br hab hba).1
          obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M ha_br
          exact ((hside_compl m).1 hm_in) (hsub hm_in)
        · -- Case 4: `mk b ∉ side ha` and `mk a ∉ side hb` ⇒ `side ha ∩ side hb = ∅`!
          let D : Set (ConnectedComponents M.val.curve.N) := side hgen ha_br ∩ side hgen hb_br
          have hDne : D.Nonempty := ⟨K, hKa, hKb⟩
          have hDcne : Dᶜ.Nonempty := ⟨ConnectedComponents.mk a.1, fun h => (side_spec hgen ha_br).1 h.1⟩
          obtain ⟨x, hx_br, hxD, hpxD⟩ := exists_node_crossing_cut M.val.curve D hDne hDcne
          by_cases hpxa : ConnectedComponents.mk (M.val.curve.partner x) ∈ side hgen ha_br
          · have hpxb : ConnectedComponents.mk (M.val.curve.partner x) ∉ side hgen hb_br :=
              fun h => hpxD ⟨hpxa, h⟩
            have hx_eq : x = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 x hx_br hxD.2 hpxb
            have hpx_eq : M.val.curve.partner x = b.1 := by rw [hx_eq, M.val.curve.partner_partner]
            exact hba (hpx_eq ▸ hpxa)
          · have hx_eq : x = M.val.curve.partner a.1 := (side_spec hgen ha_br).2.2 x hx_br hxD.1 hpxa
            have hpx_eq : M.val.curve.partner x = a.1 := by rw [hx_eq, M.val.curve.partner_partner]
            by_cases hpxb : ConnectedComponents.mk (M.val.curve.partner x) ∈ side hgen hb_br
            · exact hab (hpx_eq ▸ hpxb)
            · have hx_eq2 : x = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 x hx_br hxD.2 hpxb
              have hab_eq : a.1 = b.1 := by
                have := congrArg M.val.curve.partner (hx_eq.symm.trans hx_eq2)
                rwa [M.val.curve.partner_partner, M.val.curve.partner_partner] at this
              exact hKne (a.2.symm.trans ((congrArg ConnectedComponents.mk hab_eq).trans b.2))
    -- Now `side ha` and `side hb` are disjoint! Check `mk a ∈ side hb`? No, check `side ha ∪ side hb = univ`!
    -- Actually, look at `mk a` and `mk b`: `mk a ∉ side ha` and `mk b ∉ side hb`.
    -- If `mk a ∉ side hb`: since `hdisj` says `side ha ∩ side hb = ∅`, look at `K_a := mk a ∈ (side ha ∪ side hb)ᶜ`!
    -- Wait: if `(side ha ∪ side hb)ᶜ` is NONEMPTY, pick `K_0 ∈ (side ha ∪ side hb)ᶜ`!
    -- Even better: `mk a ∉ side ha` and `mk b ∉ side hb`. If `mk a ∈ side hb`, then `mk b ∈ side ha`?
    -- Wait: `side ha` and `side hb` are DISJOINT, and `mk (partner a) ∈ side ha`!
    -- If `mk a ∉ side hb`, then `mk a ∈ (side ha)ᶜ ∩ (side hb)ᶜ`:
    -- Wait: since `mk a` has `≥ 3` special points, at most 2 of them point to `a` (giving `side ha`) and to `mk b`
    -- (containing `side hb`? Wait `b` points AWAY from `a` if `mk a ∉ side hb`!).
    -- So any THIRD special point on `mk a` yields a mark in `(side ha)ᶜ ∩ (side hb)ᶜ`, contradicting `hside_compl`!!
    have ha_in_b : ConnectedComponents.mk a.1 ∈ side hgen hb_br := by
      by_contra ha_not_b
      set Ka := ConnectedComponents.mk a.1
      have hKa_ne_b : Ka ≠ ConnectedComponents.mk b.1 := fun h => hKne (a.2.symm.trans (h.trans b.2))
      obtain ⟨hfinA, h3A⟩ := specialOn_finite_and_three_le M Ka
      let bad : Set M.val.curve.N := {a.1, dir hgen hKa_ne_b}
      have hbad_le : bad.ncard ≤ 2 :=
        (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      have hex_q : ∃ q ∈ DM.specialOn M.val Ka, q ∉ bad := by
        by_contra hall; push_neg at hall
        have hle := Set.ncard_le_ncard hall (Set.toFinite bad); omega
      obtain ⟨q, ⟨hqK, hqsp⟩, hqnot⟩ := hex_q
      have hq_ne_a : q ≠ a.1 := fun h => hqnot (Or.inl h)
      have hq_ne_d : q ≠ dir hgen hKa_ne_b := fun h => hqnot (Or.inr h)
      -- Any mark at/beyond `q` lies outside BOTH `side ha` AND `side hb`!
      have hm_neither : ∃ m : Fin n,
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∉ side hgen ha_br ∧
          ConnectedComponents.mk (smoothLift (M.val.mark_not_mem_nodes m)) ∉ side hgen hb_br := by
        rcases hqsp with hq_br | ⟨m, hm⟩
        · obtain ⟨m, _, _, hm_in, _⟩ := exists_two_marks_in_side M hq_br
          refine ⟨m, ?_, ?_⟩
          · exact Set.disjoint_left.1 (side_disjoint_of_same_comp hgen hq_br ha_br hqK hq_ne_a) hm_in
          · -- Show `side hq` is disjoint from `side hb`!
            -- Since `mk b ∈ side (dir hKa_ne_b)` and `side hq` is disjoint from `side (dir hKa_ne_b)`:
            have hdisj_qd := side_disjoint_of_same_comp hgen hq_br (dir_mem_branchPoints hgen hKa_ne_b)
              (hqK.trans (dir_mk hgen hKa_ne_b).symm) hq_ne_d
            -- Also `side hb ⊆ side (dir hKa_ne_b)` because `mk b ∈ side (dir hKa_ne_b)` and `Ka ∉ side hb`!
            have hsub_bd := (side_ssubset_of_mem_of_not_mem hgen (dir_mem_branchPoints hgen hKa_ne_b) hb_br
              (mem_side_dir hgen hKa_ne_b) (by rw [dir_mk hgen hKa_ne_b]; exact ha_not_b)).1
            exact fun h => Set.disjoint_left.1 hdisj_qd hm_in (hsub_bd h)
        · refine ⟨m, ?_, ?_⟩
          · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
              (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
            rw [hqm, hqK]; exact (side_spec hgen ha_br).1
          · have hqm : smoothLift (M.val.mark_not_mem_nodes m) = q :=
              (smoothLift_unique (M.val.mark_not_mem_nodes m) hm.symm).symm
            rw [hqm, hqK]; exact ha_not_b
      obtain ⟨m, hma, hmb⟩ := hm_neither
      exact hma ((hside_compl m).2 hmb)
    -- Now `mk a ∈ side hb` AND `side ha ∩ side hb = ∅`, so `mk (partner a) ∉ side hb`!
    have hpa_not_b : ConnectedComponents.mk (M.val.curve.partner a.1) ∉ side hgen hb_br :=
      Set.disjoint_left.1 hdisj (side_spec hgen ha_br).2.1
    have ha_eq : a.1 = M.val.curve.partner b.1 := (side_spec hgen hb_br).2.2 a.1 ha_br ha_in_b hpa_not_b
    rw [ha_eq, M.val.curve.partner_partner]

/-! ### Section 3: Point separation on a single curve & global injectivity of `crossRatioTuple` -/

/-- On a single stable genus-0 curve `M` (`n ≥ 3`), two points `x, y ∈ M.val.curve.C` with the
same `tripleMap M.val t`-image for every `t : MarkTriple n` must be equal. -/
lemma point_eq_of_tripleMap_eq {n : ℕ} (M : DM.StableMarked 0 n)
    {x y : M.val.curve.C} (h : ∀ t : MarkTriple n, tripleMap M.val t x = tripleMap M.val t y) :
    x = y := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  by_contra hne
  -- Choose lifts `a, b ∈ M.val.curve.N` minimizing the number of components strictly separating them,
  -- or directly: pick any lift `a` of `x` and `b` of `y`, and if `a = dir(mk a, mk b)` replace `a`
  -- by `partner a` (reducing `(side ha).ncard`!).
  have hstep : ∀ (k : ℕ) (a b : M.val.curve.N),
      M.val.curve.ν a = x → M.val.curve.ν b = y →
      (∀ (ha : a ∈ M.val.curve.branchPoints), ConnectedComponents.mk b ∈ side hgen ha →
        (side hgen ha).ncard ≤ k) → False := by
    intro k
    induction k with
    | zero =>
      intro a b haν hbν hle
      obtain ⟨t, ht⟩ := exists_triple_with_median M (ConnectedComponents.mk a)
      have heq := h t
      rw [← haν, ← hbν] at heq
      unfold tripleMap at heq
      rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν, threeMarkLift_of_mem M.val _ _ _ ht.symm] at heq
      by_cases habK : ConnectedComponents.mk b = tripleMedian M.val t
      · rw [threeMarkLift_of_mem M.val _ _ _ habK] at heq
        have hab := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        exact hne (haν.symm.trans ((congrArg M.val.curve.ν hab).trans hbν))
      · rw [threeMarkLift_of_ne M.val _ _ _ habK] at heq
        have ha_eq : a = dir hgen (Ne.symm habK) :=
          congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        have ha_br : a ∈ M.val.curve.branchPoints := ha_eq ▸ dir_mem_branchPoints hgen (Ne.symm habK)
        have hb_in : ConnectedComponents.mk b ∈ side hgen ha_br := by
          have := mem_side_dir hgen (Ne.symm habK)
          convert this using 2
        haveI : Finite (ConnectedComponents M.val.curve.N) := finite_connectedComponents_N M.val.curve
        have hpos : 0 < (side hgen ha_br).ncard :=
          (Set.ncard_pos (Set.toFinite _)).2 ⟨ConnectedComponents.mk b, hb_in⟩
        have h0 := hle ha_br hb_in
        omega
    | succ m ih =>
      intro a b haν hbν hle
      obtain ⟨t, ht⟩ := exists_triple_with_median M (ConnectedComponents.mk a)
      have heq := h t
      rw [← haν, ← hbν] at heq
      unfold tripleMap at heq
      rw [threeMarkMap_comp_ν, threeMarkMap_comp_ν, threeMarkLift_of_mem M.val _ _ _ ht.symm] at heq
      by_cases habK : ConnectedComponents.mk b = tripleMedian M.val t
      · rw [threeMarkLift_of_mem M.val _ _ _ habK] at heq
        have hab := congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        exact hne (haν.symm.trans ((congrArg M.val.curve.ν hab).trans hbν))
      · rw [threeMarkLift_of_ne M.val _ _ _ habK] at heq
        have ha_eq : a = dir hgen (Ne.symm habK) :=
          congrArg Subtype.val ((tripleChart M.val t).toEquiv.injective heq)
        have ha_br : a ∈ M.val.curve.branchPoints := ha_eq ▸ dir_mem_branchPoints hgen (Ne.symm habK)
        have hb_in : ConnectedComponents.mk b ∈ side hgen ha_br := by
          have := mem_side_dir hgen (Ne.symm habK)
          convert this using 2
        -- Step across the node `x = ν a = ν (partner a)` to `a' := partner a`!
        refine ih (M.val.curve.partner a) b ((M.val.curve.ν_partner a).trans haν) hbν ?_
        intro hpa_br hb_in'
        -- Either `partner a = a` (impossible!) or `mk b ∈ side hpa_br` with `side hpa_br ⊂ side ha_br`!
        -- Wait: `hpa_br` is for `partner a` itself; `side hpa_br = (side ha_br)ᶜ`, so `mk b ∈ side hpa_br`
        -- contradicts `hb_in : mk b ∈ side ha_br`!
        have hsp : side hgen hpa_br = (side hgen ha_br)ᶜ := by
          have := side_partner hgen ha_br
          convert this using 2
        rw [hsp] at hb_in'
        exact False.elim (hb_in' hb_in)
  obtain ⟨a, haν⟩ := M.val.curve.ν_surjective x
  obtain ⟨b, hbν⟩ := M.val.curve.ν_surjective y
  haveI : Finite (ConnectedComponents M.val.curve.N) := finite_connectedComponents_N M.val.curve
  exact hstep (Nat.card (ConnectedComponents M.val.curve.N)) a b haν hbν fun ha _ => by
    have : (side hgen ha).ncard ≤ (Set.univ : Set (ConnectedComponents M.val.curve.N)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rwa [Set.ncard_univ] at this

/-- **Main theorem of this module**: for every `n ≥ 3`, `crossRatioTuple n` is injective on
`DM.PointedClasses 0 n`. -/
theorem crossRatioTuple_injective {n : ℕ} (_hn : 3 ≤ n) :
    Function.Injective (crossRatioTuple n) := by
  intro p₁ p₂ hp
  induction p₁ using Quotient.inductionOn with
  | h q₁ =>
    induction p₂ using Quotient.inductionOn with
    | h q₂ =>
      rcases q₁ with ⟨M₁, z₁⟩
      rcases q₂ with ⟨M₂, z₂⟩
      rw [crossRatioTuple_mk, crossRatioTuple_mk, Prod.mk.injEq] at hp
      have hpt : ∀ t : MarkTriple n, tripleMap M₁.val t z₁ = tripleMap M₂.val t z₂ :=
        fun t => congrFun hp.1 t
      have hmk : ∀ (t : MarkTriple n) (l : Fin n),
          tripleMap M₁.val t (M₁.val.mark l) = tripleMap M₂.val t (M₂.val.mark l) :=
        fun t l => congrFun hp.2 (t, l)
      -- Step 1: Build `L : M₁.val.curve.N ≃ₘ^ω M₂.val.curve.N` componentwise via `tripleChart`!
      have hmed_iff : ∀ t t' : MarkTriple n,
          tripleMedian M₁.val t' = tripleMedian M₁.val t ↔
            tripleMedian M₂.val t' = tripleMedian M₂.val t := by
        intro t t'
        rw [tripleMedian_eq_iff M₁ t t', tripleMedian_eq_iff M₂ t t']
        simp only [hmk]
      -- Componentwise transition independence: if `tripleMedian M₁ t' = tripleMedian M₁ t`, then
      -- `(tripleChart M₂ t).symm ∘ tripleChart M₁ t = (tripleChart M₂ t').symm ∘ tripleChart M₁ t'`!
      have hindep : ∀ (t t' : MarkTriple n)
          (ht : tripleMedian M₁.val t' = tripleMedian M₁.val t)
          (x : M₁.val.curve.N) (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).1 =
            ((tripleChart M₂.val t').symm (tripleChart M₁.val t' ⟨x, ht.symm ▸ hx⟩)).1 := by
        intro t t' ht x hx
        have ht2 : tripleMedian M₂.val t' = tripleMedian M₂.val t := (hmed_iff t t').1 ht
        -- Transport `tripleChart M₁ t'` and `tripleChart M₂ t'` to the same `Opens` via `ht`, `ht2`.
        let cast₁ : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), (isClopen_compSet M₁.val.curve _).2⟩ :
            TopologicalSpace.Opens M₁.val.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
            (⟨compSet M₁.val.curve (tripleMedian M₁.val t'), (isClopen_compSet M₁.val.curve _).2⟩ :
            TopologicalSpace.Opens M₁.val.curve.N) :=
          { toFun := fun u => ⟨u.1, ht.symm ▸ u.2⟩
            invFun := fun u => ⟨u.1, ht ▸ u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            contMDiff_toFun := contMDiff_to_opens contMDiff_subtype_val
            contMDiff_invFun := contMDiff_to_opens contMDiff_subtype_val }
        let cast₂ : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), (isClopen_compSet M₂.val.curve _).2⟩ :
            TopologicalSpace.Opens M₂.val.curve.N) ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t'), (isClopen_compSet M₂.val.curve _).2⟩ :
            TopologicalSpace.Opens M₂.val.curve.N) :=
          { toFun := fun u => ⟨u.1, ht2.symm ▸ u.2⟩
            invFun := fun u => ⟨u.1, ht2 ▸ u.2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            contMDiff_toFun := contMDiff_to_opens contMDiff_subtype_val
            contMDiff_invFun := contMDiff_to_opens contMDiff_subtype_val }
        let φ₁ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
          (tripleChart M₁.val t).symm.trans (cast₁.trans (tripleChart M₁.val t'))
        let φ₂ : AN.RiemannSphere ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ AN.RiemannSphere :=
          (tripleChart M₂.val t).symm.trans (cast₂.trans (tripleChart M₂.val t'))
        -- Show `φ₁.symm.trans φ₂ = id` by `riemannSphere_aut_fix_three` at `(0, 1, ∞)`!
        have hgen₁ : M₁.val.curve.arithmeticGenus = 0 := by simpa using M₁.val.genus_eq
        have hgen₂ : M₂.val.curve.arithmeticGenus = 0 := by simpa using M₂.val.genus_eq
        have hphi : ∀ (s : AN.RiemannSphere), φ₁ s = φ₂ s := by
          have hfix := riemannSphere_aut_fix_three (φ₁.symm.trans φ₂)
            (OnePoint.some 0) (OnePoint.some 1) OnePoint.infty
            (fun h => zero_ne_one (OnePoint.coe_injective h))
            (OnePoint.coe_ne_infty 1) (OnePoint.coe_ne_infty 0)
          -- Wait: easier to check `φ₂.symm.trans φ₁` fixes `tripleMap M₁ t (mark t'.i/j/k)`!
          -- Better: `φ₁ (tripleMap M₁ t (mark m)) = tripleMap M₁ t' (mark m)` for EVERY `m : Fin n`!
          have hact₁ : ∀ m : Fin n, φ₁ (tripleMap M₁.val t (M₁.val.mark m)) =
              tripleMap M₁.val t' (M₁.val.mark m) := fun m => by
            rw [tripleMap_mark_eq M₁.val t m, tripleMap_mark_eq M₁.val t' m]
            show tripleChart M₁.val t' (cast₁ ((tripleChart M₁.val t).symm (tripleChart M₁.val t _))) = _
            rw [(tripleChart M₁.val t).symm_apply_apply]
            congr 1; apply Subtype.ext
            change specialPointOn hgen₁ (tripleMedian M₁.val t) _ =
              specialPointOn hgen₁ (tripleMedian M₁.val t') _
            rw [ht]
          have hact₂ : ∀ m : Fin n, φ₂ (tripleMap M₂.val t (M₂.val.mark m)) =
              tripleMap M₂.val t' (M₂.val.mark m) := fun m => by
            rw [tripleMap_mark_eq M₂.val t m, tripleMap_mark_eq M₂.val t' m]
            show tripleChart M₂.val t' (cast₂ ((tripleChart M₂.val t).symm (tripleChart M₂.val t _))) = _
            rw [(tripleChart M₂.val t).symm_apply_apply]
            congr 1; apply Subtype.ext
            change specialPointOn hgen₂ (tripleMedian M₂.val t) _ =
              specialPointOn hgen₂ (tripleMedian M₂.val t') _
            rw [ht2]
          have hfix0 : (φ₁.symm.trans φ₂) (OnePoint.some 0) = OnePoint.some 0 := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.1)) = OnePoint.some 0 := by
              rw [hact₁ t'.1.1]; exact threeMarkMap_mark_i M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.1)) = OnePoint.some 0 := by
              rw [hact₂ t'.1.1]; exact threeMarkMap_mark_i M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm (OnePoint.some 0)) = OnePoint.some 0
            calc φ₂ (φ₁.symm (OnePoint.some 0))
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.1)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.1)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.1)) := by rw [hmk t t'.1.1]
              _ = OnePoint.some 0 := h2
          have hfix1 : (φ₁.symm.trans φ₂) (OnePoint.some 1) = OnePoint.some 1 := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)) = OnePoint.some 1 := by
              rw [hact₁ t'.1.2.1]; exact threeMarkMap_mark_j M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.1)) = OnePoint.some 1 := by
              rw [hact₂ t'.1.2.1]; exact threeMarkMap_mark_j M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm (OnePoint.some 1)) = OnePoint.some 1
            calc φ₂ (φ₁.symm (OnePoint.some 1))
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.2.1)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.1)) := by rw [hmk t t'.1.2.1]
              _ = OnePoint.some 1 := h2
          have hfixInf : (φ₁.symm.trans φ₂) OnePoint.infty = OnePoint.infty := by
            have h1 : φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)) = OnePoint.infty := by
              rw [hact₁ t'.1.2.2]; exact threeMarkMap_mark_k M₁.val t'.2.1 t'.2.2.1 t'.2.2.2
            have h2 : φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.2)) = OnePoint.infty := by
              rw [hact₂ t'.1.2.2]; exact threeMarkMap_mark_k M₂.val t'.2.1 t'.2.2.1 t'.2.2.2
            change φ₂ (φ₁.symm OnePoint.infty) = OnePoint.infty
            calc φ₂ (φ₁.symm OnePoint.infty)
                = φ₂ (φ₁.symm (φ₁ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)))) := by rw [h1]
              _ = φ₂ (tripleMap M₁.val t (M₁.val.mark t'.1.2.2)) := by rw [φ₁.symm_apply_apply]
              _ = φ₂ (tripleMap M₂.val t (M₂.val.mark t'.1.2.2)) := by rw [hmk t t'.1.2.2]
              _ = OnePoint.infty := h2
          intro s
          have := hfix hfix0 hfix1 hfixInf (φ₁ s)
          change φ₂ (φ₁.symm (φ₁ s)) = φ₁ s at this
          rw [φ₁.symm_apply_apply] at this
          exact this.symm
        have hval := hphi (tripleChart M₁.val t ⟨x, hx⟩)
        change tripleChart M₁.val t' (cast₁ ((tripleChart M₁.val t).symm (tripleChart M₁.val t ⟨x, hx⟩))) =
          tripleChart M₂.val t' (cast₂ ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩))) at hval
        rw [(tripleChart M₁.val t).symm_apply_apply] at hval
        have hinv := congrArg (tripleChart M₂.val t').symm hval
        rw [(tripleChart M₂.val t').symm_apply_apply] at hinv
        exact (congrArg Subtype.val hinv).symm
      -- Now define `fwd : M₁.val.curve.N → M₂.val.curve.N` and `bwd : M₂.val.curve.N → M₁.val.curve.N`!
      let pick₁ : ConnectedComponents M₁.val.curve.N → MarkTriple n :=
        fun K => Classical.choose (exists_triple_with_median M₁ K)
      have hpick₁ : ∀ K, tripleMedian M₁.val (pick₁ K) = K :=
        fun K => Classical.choose_spec (exists_triple_with_median M₁ K)
      let pick₂ : ConnectedComponents M₂.val.curve.N → MarkTriple n :=
        fun K => Classical.choose (exists_triple_with_median M₂ K)
      have hpick₂ : ∀ K, tripleMedian M₂.val (pick₂ K) = K :=
        fun K => Classical.choose_spec (exists_triple_with_median M₂ K)
      let fwd : M₁.val.curve.N → M₂.val.curve.N := fun x =>
        let t := pick₁ (ConnectedComponents.mk x)
        ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, (hpick₁ _).symm⟩)).1
      let bwd : M₂.val.curve.N → M₁.val.curve.N := fun y =>
        let t := pick₂ (ConnectedComponents.mk y)
        ((tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, (hpick₂ _).symm⟩)).1
      have hfwd_eq : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          fwd x = ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).1 := by
        intro t x hx
        have ht : tripleMedian M₁.val (pick₁ (ConnectedComponents.mk x)) = tripleMedian M₁.val t :=
          (hpick₁ _).trans hx
        exact (hindep t (pick₁ (ConnectedComponents.mk x)) ht x hx).symm
      -- Symmetric independence for `bwd` (obtained by swapping `M₁` and `M₂`!):
      have hfwd_comp : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          ConnectedComponents.mk (fwd x) = tripleMedian M₂.val t := by
        intro t x hx
        rw [hfwd_eq t x hx]
        exact ((tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩)).2
      have hfwd_chart : ∀ (t : MarkTriple n) (x : M₁.val.curve.N)
          (hx : ConnectedComponents.mk x = tripleMedian M₁.val t),
          tripleChart M₂.val t ⟨fwd x, hfwd_comp t x hx⟩ = tripleChart M₁.val t ⟨x, hx⟩ := by
        intro t x hx
        have hsub : (⟨fwd x, hfwd_comp t x hx⟩ :
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t), (isClopen_compSet M₂.val.curve _).2⟩ :
              TopologicalSpace.Opens M₂.val.curve.N)) =
            (tripleChart M₂.val t).symm (tripleChart M₁.val t ⟨x, hx⟩) :=
          Subtype.ext (hfwd_eq t x hx)
        rw [hsub, (tripleChart M₂.val t).apply_symm_apply]
      have hleft : Function.LeftInverse bwd fwd := by
        intro x
        set t := pick₁ (ConnectedComponents.mk x)
        have hx : ConnectedComponents.mk x = tripleMedian M₁.val t := (hpick₁ _).symm
        set t' := pick₂ (ConnectedComponents.mk (fwd x))
        have ht2 : tripleMedian M₂.val t' = tripleMedian M₂.val t :=
          (hpick₂ _).trans (hfwd_comp t x hx)
        have ht1 : tripleMedian M₁.val t' = tripleMedian M₁.val t := (hmed_iff t t').2 ht2
        have hy : ConnectedComponents.mk (fwd x) = tripleMedian M₂.val t' := (hpick₂ _).symm
        have h1 := hfwd_chart t' x (hx.trans ht1.symm)
        have hsub : (⟨fwd x, hfwd_comp t' x (hx.trans ht1.symm)⟩ :
            (⟨compSet M₂.val.curve (tripleMedian M₂.val t'), (isClopen_compSet M₂.val.curve _).2⟩ :
              TopologicalSpace.Opens M₂.val.curve.N)) = ⟨fwd x, hy⟩ := rfl
        show ((tripleChart M₁.val t').symm (tripleChart M₂.val t' ⟨fwd x, hy⟩)).1 = x
        rw [← hsub, h1, (tripleChart M₁.val t').symm_apply_apply]
      have hright : Function.RightInverse bwd fwd := by
        intro y
        set t := pick₂ (ConnectedComponents.mk y)
        have hy : ConnectedComponents.mk y = tripleMedian M₂.val t := (hpick₂ _).symm
        have hbx : ConnectedComponents.mk (bwd y) = tripleMedian M₁.val t :=
          ((tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, hy⟩)).2
        rw [hfwd_eq t (bwd y) hbx]
        have hsub : (⟨bwd y, hbx⟩ :
            (⟨compSet M₁.val.curve (tripleMedian M₁.val t), (isClopen_compSet M₁.val.curve _).2⟩ :
              TopologicalSpace.Opens M₁.val.curve.N)) =
            (tripleChart M₁.val t).symm (tripleChart M₂.val t ⟨y, hy⟩) := rfl
        rw [hsub, (tripleChart M₁.val t).apply_symm_apply, (tripleChart M₂.val t).symm_apply_apply]
      have hfwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω fwd := by
        intro x
        set t := pick₁ (ConnectedComponents.mk x)
        have hopen : IsOpen (compSet M₁.val.curve (tripleMedian M₁.val t)) :=
          (isClopen_compSet M₁.val.curve _).2
        have hx : x ∈ compSet M₁.val.curve (tripleMedian M₁.val t) := (hpick₁ _).symm
        have hloc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), hopen⟩ :
              TopologicalSpace.Opens M₁.val.curve.N) => fwd u.1) ⟨x, hx⟩ := by
          have heq : (fun u : (⟨compSet M₁.val.curve (tripleMedian M₁.val t), hopen⟩ :
              TopologicalSpace.Opens M₁.val.curve.N) => fwd u.1) =
              fun u => ((tripleChart M₂.val t).symm (tripleChart M₁.val t u)).1 :=
            funext fun u => hfwd_eq t u.1 u.2
          rw [heq]
          exact (contMDiff_subtype_val.comp
            ((tripleChart M₂.val t).symm.contMDiff.comp (tripleChart M₁.val t).contMDiff)) ⟨x, hx⟩
        exact contMDiffAt_subtype_iff.1 hloc
      have hbwd_hol : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω bwd := by
        intro y
        set t := pick₂ (ConnectedComponents.mk y)
        have hopen : IsOpen (compSet M₂.val.curve (tripleMedian M₂.val t)) :=
          (isClopen_compSet M₂.val.curve _).2
        have hy : y ∈ compSet M₂.val.curve (tripleMedian M₂.val t) := (hpick₂ _).symm
        have hloc : ContMDiffAt 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ω
            (fun u : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), hopen⟩ :
              TopologicalSpace.Opens M₂.val.curve.N) => bwd u.1) ⟨y, hy⟩ := by
          have heq : (fun u : (⟨compSet M₂.val.curve (tripleMedian M₂.val t), hopen⟩ :
              TopologicalSpace.Opens M₂.val.curve.N) => bwd u.1) =
              fun u => ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).1 := by
            funext u
            -- Since `u` lies in `tripleMedian M₂ t`, `fwd` on `bwd u` is `u` and `bwd u` lies in `tripleMedian M₁ t`!
            have hu : ConnectedComponents.mk u.1 = tripleMedian M₂.val t := u.2
            have h1 := hright u.1
            set z := ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).1
            have hz : ConnectedComponents.mk z = tripleMedian M₁.val t :=
              ((tripleChart M₁.val t).symm (tripleChart M₂.val t u)).2
            have hfz : fwd z = u.1 := by
              rw [hfwd_eq t z hz]
              have hsub : (⟨z, hz⟩ : _) = (tripleChart M₁.val t).symm (tripleChart M₂.val t u) := rfl
              rw [hsub, (tripleChart M₁.val t).apply_symm_apply, (tripleChart M₂.val t).symm_apply_apply]
            have := hleft z
            rwa [hfz] at this
          rw [heq]
          exact (contMDiff_subtype_val.comp
            ((tripleChart M₁.val t).symm.contMDiff.comp (tripleChart M₂.val t).contMDiff)) ⟨y, hy⟩
        exact contMDiffAt_subtype_iff.1 hloc
      let L : M₁.val.curve.N ≃ₘ^ω⟮𝓘(ℂ, ℂ), 𝓘(ℂ, ℂ)⟯ M₂.val.curve.N :=
        { toFun := fwd
          invFun := bwd
          left_inv := hleft
          right_inv := hright
          contMDiff_toFun := hfwd_hol
          contMDiff_invFun := hbwd_hol }
      -- Step 2: Check `L` preserves node pairings (`Paired`) and marks!
      have hL_paired : ∀ a b : M₁.val.curve.N,
          M₁.val.curve.Paired a b ↔ M₂.val.curve.Paired (L a) (L b) := by
        intro a b
        set t₁ := pick₁ (ConnectedComponents.mk a)
        set t₂ := pick₁ (ConnectedComponents.mk b)
        have ha : ConnectedComponents.mk a = tripleMedian M₁.val t₁ := (hpick₁ _).symm
        have hb : ConnectedComponents.mk b = tripleMedian M₁.val t₂ := (hpick₁ _).symm
        have hLa : ConnectedComponents.mk (L a) = tripleMedian M₂.val t₁ := hfwd_comp t₁ a ha
        have hLb : ConnectedComponents.mk (L b) = tripleMedian M₂.val t₂ := hfwd_comp t₂ b hb
        have h1 := paired_iff_mark_fibres_compl M₁ t₁ t₂ ⟨a, ha⟩ ⟨b, hb⟩
        have h2 := paired_iff_mark_fibres_compl M₂ t₁ t₂ ⟨L a, hLa⟩ ⟨L b, hLb⟩
        rw [h1, h2]
        have hca : tripleChart M₂.val t₁ ⟨L a, hLa⟩ = tripleChart M₁.val t₁ ⟨a, ha⟩ :=
          hfwd_chart t₁ a ha
        have hcb : tripleChart M₂.val t₂ ⟨L b, hLb⟩ = tripleChart M₁.val t₂ ⟨b, hb⟩ :=
          hfwd_chart t₂ b hb
        simp only [ne_eq, hca, hcb, hmk, hmed_iff t₂ t₁]
      have hL_ν : ∀ a b : M₁.val.curve.N, M₁.val.curve.ν a = M₁.val.curve.ν b ↔
          M₂.val.curve.ν (L a) = M₂.val.curve.ν (L b) := by
        intro a b
        constructor
        · intro h
          by_cases hab : a = b
          · rw [hab]
          · exact ((hL_paired a b).1 ⟨hab, h⟩).2
        · intro h
          by_cases hab : a = b
          · rw [hab]
          · exact ((hL_paired a b).2 ⟨fun h' => hab (L.toEquiv.injective h'), h⟩).2
      have hL_mark : ∀ l : Fin n,
          L (smoothLift (M₁.val.mark_not_mem_nodes l)) =
            smoothLift (M₂.val.mark_not_mem_nodes l) := by
        intro l
        set p₁ := smoothLift (M₁.val.mark_not_mem_nodes l)
        set t := pick₁ (ConnectedComponents.mk p₁)
        have hp₁ : ConnectedComponents.mk p₁ = tripleMedian M₁.val t := (hpick₁ _).symm
        have hp₂ : ConnectedComponents.mk (smoothLift (M₂.val.mark_not_mem_nodes l)) =
            tripleMedian M₂.val t := by
          rw [mark_on_median_iff M₂ t l]
          have h1 := (mark_on_median_iff M₁ t l).1 hp₁
          intro l' hl'
          rw [← hmk t l', ← hmk t l]
          exact h1 l' hl'
        have hgen₁ : M₁.val.curve.arithmeticGenus = 0 := by simpa using M₁.val.genus_eq
        have hgen₂ : M₂.val.curve.arithmeticGenus = 0 := by simpa using M₂.val.genus_eq
        have hch1 : tripleChart M₁.val t ⟨p₁, hp₁⟩ = tripleMap M₁.val t (M₁.val.mark l) := by
          rw [tripleMap_mark_eq M₁.val t l]
          congr 1; exact Subtype.ext (specialPointOn_of_eq hgen₁ hp₁).symm
        have hch2 : tripleChart M₂.val t ⟨smoothLift (M₂.val.mark_not_mem_nodes l), hp₂⟩ =
            tripleMap M₂.val t (M₂.val.mark l) := by
          rw [tripleMap_mark_eq M₂.val t l]
          congr 1; exact Subtype.ext (specialPointOn_of_eq hgen₂ hp₂).symm
        have heq := hfwd_chart t p₁ hp₁
        rw [hch1, hmk t l, ← hch2] at heq
        exact congrArg Subtype.val ((tripleChart M₂.val t).toEquiv.injective heq)
      -- Descend `L` to `e : MarkedCurve.Iso M₁.val M₂.val`!
      let s₁ := Function.surjInv M₁.val.curve.ν_surjective
      let s₂ := Function.surjInv M₂.val.curve.ν_surjective
      have hs₁ : ∀ c, M₁.val.curve.ν (s₁ c) = c := Function.surjInv_eq M₁.val.curve.ν_surjective
      have hs₂ : ∀ c, M₂.val.curve.ν (s₂ c) = c := Function.surjInv_eq M₂.val.curve.ν_surjective
      let e : MarkedCurve.Iso M₁.val M₂.val :=
        { lift := L
          hom :=
            { toFun := fun c => M₂.val.curve.ν (L (s₁ c))
              invFun := fun c => M₁.val.curve.ν (L.symm (s₂ c))
              left_inv := fun c => by
                change M₁.val.curve.ν (L.symm (s₂ (M₂.val.curve.ν (L (s₁ c))))) = c
                have h1 : M₂.val.curve.ν (L (L.symm (s₂ (M₂.val.curve.ν (L (s₁ c)))))) =
                    M₂.val.curve.ν (L (s₁ c)) := by
                  rw [L.apply_symm_apply, hs₂]
                exact ((hL_ν _ _).2 h1).trans (hs₁ c)
              right_inv := fun c => by
                change M₂.val.curve.ν (L (s₁ (M₁.val.curve.ν (L.symm (s₂ c))))) = c
                have h1 : M₁.val.curve.ν (s₁ (M₁.val.curve.ν (L.symm (s₂ c)))) =
                    M₁.val.curve.ν (L.symm (s₂ c)) := hs₁ _
                have h2 := (hL_ν _ _).1 h1
                rwa [L.apply_symm_apply, hs₂] at h2 }
          hom_ν := fun a => by
            change M₂.val.curve.ν (L (s₁ (M₁.val.curve.ν a))) = M₂.val.curve.ν (L a)
            exact (hL_ν _ _).1 (hs₁ (M₁.val.curve.ν a))
          hom_mark := fun l => by
            change M₂.val.curve.ν (L (s₁ (M₁.val.mark l))) = M₂.val.mark l
            rw [← smoothLift_ν (M₁.val.mark_not_mem_nodes l),
              (hL_ν _ _).1 (hs₁ _), hL_mark l, smoothLift_ν] }
      -- Step 3: Show `e.hom z₁ = z₂` by `point_eq_of_tripleMap_eq`!
      have hez : e.hom z₁ = z₂ := by
        refine point_eq_of_tripleMap_eq M₂ fun t => ?_
        unfold tripleMap
        rw [threeMarkMap_iso_invariant e t.2.1 t.2.2.1 t.2.2.2 z₁]
        exact hpt t
      exact Quotient.sound ⟨e.hom, (DM.iso_mem_iff).2 ⟨e, rfl⟩, e.hom_mark, hez⟩

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique
end
