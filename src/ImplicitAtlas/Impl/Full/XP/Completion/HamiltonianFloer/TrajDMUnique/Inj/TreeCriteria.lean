import ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj.Uniqueness
import ImplicitAtlas.Specs.Full.DM.GromovBasis

/-!
# Dual-Tree Criteria from 3-Mark Stabilization Evaluations

Consequences of stability (`≥ 3` special points on every rational component) and
characterizations of median equality, mark-on-component incidence, and branch mark-fibres
purely in terms of `tripleMap` on marks.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter
open ImplicitAtlas.Full ImplicitAtlas.Full.GW ImplicitAtlas.Full.DM ImplicitAtlas.Full.AN
open ImplicitAtlas.Full.DM.Impl.StableComponents
open ImplicitAtlas.Full.HF.TrajDMUniqueSplit

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj

lemma specialOn_finite_and_three_le {n : ℕ} (M : DM.StableMarked 0 n)
    (K : ConnectedComponents M.val.curve.N) :
    (DM.specialOn M.val K).Finite ∧ 3 ≤ (DM.specialOn M.val K).ncard := by
  have hgen : M.val.curve.arithmeticGenus = 0 := by simpa using M.val.genus_eq
  have hfin : (DM.specialOn M.val K).Finite := by
    have hsub : DM.specialOn M.val K ⊆
        M.val.curve.branchPoints ∪
          (Set.range fun i : Fin n => smoothLift (M.val.mark_not_mem_nodes i)) := by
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
    have hle2 := Set.ncard_insert_le (M.val.curve.partner b)
      (DM.specialOn M.val K \ {M.val.curve.partner b})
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
  refine ⟨l₁, l₂, fun h => hx12 (hl₁_eq.trans ((by subst h; rfl :
    smoothLift (M.val.mark_not_mem_nodes l₁) = _).trans hl₂_eq.symm)), ?_, ?_⟩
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
        ⟨smoothLift (M.val.mark_not_mem_nodes l), b, hne',
          smoothLift_ν _, hν.symm.trans (smoothLift_ν _)⟩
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

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.TrajDMUnique.Inj
