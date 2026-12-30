import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Specs.Full.EQ.SimplexModelSplit
import ImplicitAtlas.Impl.Full.EQ.MFSimplexModel.Cells.SimplexCube

/-!
# Strict transitivity and face identifications for `simplexFaceIndex`

Proves:
1. `strictFaces_simplexFaceIndex : strictFaces simplexFaceIndex`
2. `isFaceIdentification_simplexFaceIndex`: every face map `simplexFaceIndex.incl n s` is a
   stratified PL isomorphism `simplexCells (s.1.card - 1) ≅ (simplexCells n)^{≤s}`.
-/

open Set
open ImplicitAtlas.Full.EQ

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFSimplex.Cells

lemma simplexFaceEmb_mem (n : ℕ) (s : (simplexCells n).S)
    (i : Fin (s.1.card - 1 + 1)) : simplexFaceEmb n s i ∈ s.1 :=
  Finset.orderEmbOfFin_mem s.1 _ i

lemma range_simplexFaceEmb (n : ℕ) (s : (simplexCells n).S) :
    Set.range (simplexFaceEmb n s) = (s.1 : Set (Fin (n + 1))) :=
  Finset.range_orderEmbOfFin s.1 _

lemma simplexFaceIndex_incl_apply (n : ℕ) (s : (simplexCells n).S)
    (x : stdSimplex ℝ (Fin (s.1.card - 1 + 1))) (i : Fin (s.1.card - 1 + 1)) :
    (simplexFaceIndex.incl n s x).1 (simplexFaceEmb n s i) = x.1 i := by
  change (∑ i' : Fin (s.1.card - 1 + 1),
    if simplexFaceEmb n s i' = simplexFaceEmb n s i then x.1 i' else 0) = x.1 i
  rw [Finset.sum_eq_single i]
  · simp
  · intro i' _ hi'
    rw [if_neg (fun h => hi' ((simplexFaceEmb n s).injective h))]
  · intro h; exact absurd (Finset.mem_univ i) h

lemma simplexFaceIndex_incl_apply_of_not_mem (n : ℕ) (s : (simplexCells n).S)
    (x : stdSimplex ℝ (Fin (s.1.card - 1 + 1))) {j : Fin (n + 1)} (hj : j ∉ s.1) :
    (simplexFaceIndex.incl n s x).1 j = 0 := by
  change (∑ i : Fin (s.1.card - 1 + 1),
    if simplexFaceEmb n s i = j then x.1 i else 0) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [if_neg (fun (h : simplexFaceEmb n s i = j) => hj (h ▸ simplexFaceEmb_mem n s i))]

/-! ### Strict transitivity (`strictFaces simplexFaceIndex`) -/

private lemma cast_simplex_val {a b : ℕ} (h : a = b) (x : stdSimplex ℝ (Fin (a + 1)))
    (j : Fin (b + 1)) :
    (cast (congrArg (fun k => (simplexCells k).space) h) x).1 j =
      x.1 (j.cast (congrArg (· + 1) h.symm)) := by
  subst h; rfl

private lemma cast_face_val {a b : ℕ} (h : a = b) (t : (simplexCells a).S) :
    (cast (congrArg (fun k => (simplexCells k).S) h) t).1 =
      t.1.map (Fin.castOrderIso (congrArg (· + 1) h)).toEmbedding := by
  subst h
  ext j; simp

lemma simplexFaceEmb_top (n : ℕ) (s : (simplexCells n).S) (hs : s.1 = Finset.univ)
    (hcard : s.1.card - 1 = n) (i : Fin (s.1.card - 1 + 1)) :
    simplexFaceEmb n s i = i.cast (congrArg (· + 1) hcard) := by
  have huniq := Finset.orderEmbOfFin_unique (s := s.1)
    (h := (Nat.sub_add_cancel (Finset.card_pos.mpr s.2)).symm)
    (f := fun j : Fin (s.1.card - 1 + 1) => j.cast (congrArg (· + 1) hcard))
    (fun j => by
      let x : Fin (n + 1) := j.cast (congrArg (· + 1) hcard)
      change x ∈ s.1
      rw [hs]
      exact Finset.mem_univ x)
    (Fin.castOrderIso (congrArg (· + 1) hcard)).strictMono
  exact (congrFun huniq i).symm

lemma simplexFaceEmb_comp (n : ℕ) (s : (simplexCells n).S)
    (t : (simplexCells (s.1.card - 1)).S)
    (hcard : t.1.card - 1 = (simplexFaceIndex.parentFace n s t).1.card - 1)
    (i : Fin (t.1.card - 1 + 1)) :
    simplexFaceEmb n s (simplexFaceEmb (s.1.card - 1) t i) =
      simplexFaceEmb n (simplexFaceIndex.parentFace n s t)
        (i.cast (congrArg (· + 1) hcard)) := by
  let g : Fin ((simplexFaceIndex.parentFace n s t).1.card - 1 + 1) → Fin (n + 1) :=
    fun j => simplexFaceEmb n s (simplexFaceEmb (s.1.card - 1) t (j.cast (congrArg (· + 1) hcard.symm)))
  have hg_mem : ∀ j, g j ∈ (simplexFaceIndex.parentFace n s t).1 := by
    intro j
    change simplexFaceEmb n s _ ∈ t.1.map (simplexFaceEmb n s).toEmbedding
    exact Finset.mem_map.mpr ⟨_, simplexFaceEmb_mem _ t _, rfl⟩
  have hg_strict : StrictMono g := by
    intro a b hab
    exact (simplexFaceEmb n s).strictMono
      ((simplexFaceEmb (s.1.card - 1) t).strictMono (by simpa using hab))
  have huniq := Finset.orderEmbOfFin_unique
    (s := (simplexFaceIndex.parentFace n s t).1)
    (h := (Nat.sub_add_cancel (Finset.card_pos.mpr (simplexFaceIndex.parentFace n s t).2)).symm)
    hg_mem hg_strict
  have hval := congrArg (fun f => f (i.cast (congrArg (· + 1) hcard))) huniq
  simpa [g] using hval

theorem strictFaces_simplexFaceIndex : strictFaces simplexFaceIndex := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n s hmax
    have hs : s.1 = Finset.univ := by
      have hle : s ≤ (simplexCells n).top := Finset.subset_univ s.1
      have htop : (simplexCells n).top ≤ s := hmax hle
      exact Finset.Subset.antisymm (Finset.subset_univ _) htop
    have hcard : simplexFaceIndex.child n s = n := by
      change s.1.card - 1 = n
      rw [hs, Finset.card_univ, Fintype.card_fin]
      omega
    refine ⟨hcard, fun x => ?_, fun t => ?_⟩
    · apply Subtype.ext; funext j
      rw [cast_simplex_val hcard x j]
      have hjeq : j = simplexFaceEmb n s (j.cast (congrArg (· + 1) hcard.symm)) := by
        rw [simplexFaceEmb_top n s hs hcard]; simp
      conv_lhs => rw [hjeq]
      exact simplexFaceIndex_incl_apply n s x _
    · apply Subtype.ext
      rw [cast_face_val hcard t]
      ext j
      simp only [simplexFaceIndex, Finset.mem_map, RelEmbedding.coe_toEmbedding,
        OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, (simplexFaceEmb_top n s hs hcard i).symm⟩
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i, hi, simplexFaceEmb_top n s hs hcard i⟩
  · intro n s t
    change t.1.card - 1 = (t.1.map (simplexFaceEmb n s).toEmbedding).card - 1
    rw [Finset.card_map]
  · intro n s t h x
    apply Subtype.ext; funext j
    change (∑ i : Fin (s.1.card - 1 + 1), if simplexFaceEmb n s i = j then
      (∑ k : Fin (t.1.card - 1 + 1), if simplexFaceEmb (s.1.card - 1) t k = i then x.1 k else 0)
      else 0) =
      ∑ k : Fin ((simplexFaceIndex.parentFace n s t).1.card - 1 + 1),
        if simplexFaceEmb n (simplexFaceIndex.parentFace n s t) k = j then
          (cast (congrArg simplexFaceIndex.cell h) x).1 k else 0
    have hlhs : (∑ i : Fin (s.1.card - 1 + 1), if simplexFaceEmb n s i = j then
        (∑ k : Fin (t.1.card - 1 + 1), if simplexFaceEmb (s.1.card - 1) t k = i then x.1 k else 0)
        else 0) =
      ∑ k : Fin (t.1.card - 1 + 1),
        if simplexFaceEmb n s (simplexFaceEmb (s.1.card - 1) t k) = j then x.1 k else 0 := by
      have hstep : ∀ i : Fin (s.1.card - 1 + 1),
          (if simplexFaceEmb n s i = j then
            (∑ k : Fin (t.1.card - 1 + 1), if simplexFaceEmb (s.1.card - 1) t k = i then x.1 k else 0)
           else 0) =
          ∑ k : Fin (t.1.card - 1 + 1),
            if simplexFaceEmb n s i = j ∧ simplexFaceEmb (s.1.card - 1) t k = i then x.1 k else 0 := by
        intro i; split_ifs with h1
        · refine Finset.sum_congr rfl fun k _ => by simp [h1]
        · symm; refine Finset.sum_eq_zero fun k _ => by simp [h1]
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single (simplexFaceEmb (s.1.card - 1) t k)]
      · simp
      · intro i _ hi
        exact if_neg (fun hh => hi hh.2.symm)
      · intro hk; exact absurd (Finset.mem_univ _) hk
    rw [hlhs]
    let e : Fin (t.1.card - 1 + 1) ≃ Fin ((simplexFaceIndex.parentFace n s t).1.card - 1 + 1) :=
      (Fin.castOrderIso (congrArg (· + 1) h)).toEquiv
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hcast : (cast (congrArg simplexFaceIndex.cell h) x).1 (e k) = x.1 k := by
      simpa [e] using cast_simplex_val h x (e k)
    rw [hcast, simplexFaceEmb_comp n s t h k]
    rfl
  · intro n s t h u
    apply Subtype.ext
    change (simplexFaceIndex.parentFace n s (simplexFaceIndex.parentFace (simplexFaceIndex.child n s) t u)).1 =
      (simplexFaceIndex.parentFace n (simplexFaceIndex.parentFace n s t)
        (cast (congrArg (fun k => (simplexCells k).S) h) u)).1
    ext j
    simp only [simplexFaceIndex, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    rw [cast_face_val h u]
    simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
      OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply]
    constructor
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨b.cast (congrArg (· + 1) h), ⟨b, hb, rfl⟩, (simplexFaceEmb_comp n s t h b).symm⟩
    · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨simplexFaceEmb (s.1.card - 1) t b, ⟨b, hb, rfl⟩, simplexFaceEmb_comp n s t h b⟩

/-! ### Face identifications (`IsFaceIdentification`) -/

/-- The linear map underlying `simplexFaceIndex.incl n s`. -/
def simplexInclLin (n : ℕ) (s : (simplexCells n).S) :
    Euc (s.1.card - 1 + 1) →ₗ[ℝ] Euc (n + 1) where
  toFun x j := ∑ i : Fin (s.1.card - 1 + 1), if simplexFaceEmb n s i = j then x i else 0
  map_add' x y := by
    funext j; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
  map_smul' c x := by
    funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring

/-- The linear retraction `Euc (n + 1) →ₗ[ℝ] Euc (s.1.card - 1 + 1)` pulling back along `simplexFaceEmb`. -/
def simplexProjLin (n : ℕ) (s : (simplexCells n).S) :
    Euc (n + 1) →ₗ[ℝ] Euc (s.1.card - 1 + 1) where
  toFun y i := y (simplexFaceEmb n s i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma isFaceIdentification_simplexFaceIndex (n : ℕ) (s : (simplexCells n).S) :
    IsFaceIdentification (simplexCells n) (simplexCells (simplexFaceIndex.child n s)) s
      (simplexFaceIndex.incl n s) (simplexFaceIndex.parentFace n s) := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy
    apply Subtype.ext; funext i
    have hval := congrFun (congrArg Subtype.val hxy) (simplexFaceEmb n s i)
    rwa [simplexFaceIndex_incl_apply, simplexFaceIndex_incl_apply] at hval
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      show Finset.univ.filter (fun j => (simplexFaceIndex.incl n s x).1 j ≠ 0) ⊆ s.1
      intro j hj
      by_contra hns
      exact (Finset.mem_filter.mp hj).2 (simplexFaceIndex_incl_apply_of_not_mem n s x hns)
    · intro hy
      have hsupp : ∀ j, j ∉ s.1 → y.1 j = 0 := by
        intro j hns
        by_contra hne
        exact hns (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
      have hsum : ∑ i : Fin (s.1.card - 1 + 1), y.1 (simplexFaceEmb n s i) = 1 := by
        have h1 : ∑ j ∈ s.1, y.1 j = ∑ j : Fin (n + 1), y.1 j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hns => hsupp j hns
        rw [y.2.2] at h1
        have hmap : Finset.univ.map (simplexFaceEmb n s).toEmbedding = s.1 := by
          ext j
          simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
          have := Set.ext_iff.mp (range_simplexFaceEmb n s) j
          simpa using this
        rw [← h1]
        conv_rhs => rw [← hmap]
        rw [Finset.sum_map]
        rfl
      let x : stdSimplex ℝ (Fin (s.1.card - 1 + 1)) :=
        ⟨fun i => y.1 (simplexFaceEmb n s i), ⟨fun i => y.2.1 _, hsum⟩⟩
      refine ⟨x, Subtype.ext ?_⟩
      funext j
      by_cases hj : j ∈ s.1
      · have hj' : j ∈ Set.range (simplexFaceEmb n s) := by rw [range_simplexFaceEmb]; exact hj
        obtain ⟨i, rfl⟩ := hj'
        exact simplexFaceIndex_incl_apply n s x i
      · rw [simplexFaceIndex_incl_apply_of_not_mem n s x hj, hsupp j hj]
  · refine ⟨{
      toFun := fun t => ⟨simplexFaceIndex.parentFace n s t, by
        show t.1.map (simplexFaceEmb n s).toEmbedding ⊆ s.1
        intro j hj
        obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
        exact simplexFaceEmb_mem n s i⟩
      invFun := fun u => ⟨Finset.univ.filter (fun i => simplexFaceEmb n s i ∈ u.1.1), by
        obtain ⟨j, hj⟩ := u.1.2
        have hjs : j ∈ s.1 := u.2 hj
        have hj' : j ∈ Set.range (simplexFaceEmb n s) := by rw [range_simplexFaceEmb]; exact hjs
        obtain ⟨i, rfl⟩ := hj'
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hj⟩⟩⟩
      left_inv := fun t => by
        apply Subtype.ext; ext i
        simp only [simplexFaceIndex, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_map, RelEmbedding.coe_toEmbedding]
        exact ⟨fun ⟨i', hi', hEq⟩ => (simplexFaceEmb n s).injective hEq ▸ hi',
          fun hi => ⟨i, hi, rfl⟩⟩
      right_inv := fun u => by
        apply Subtype.ext; apply Subtype.ext; ext j
        simp only [simplexFaceIndex, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        constructor
        · rintro ⟨i, hi, rfl⟩; exact hi
        · intro hj
          have hjs : j ∈ s.1 := u.2 hj
          have hj' : j ∈ Set.range (simplexFaceEmb n s) := by rw [range_simplexFaceEmb]; exact hjs
          obtain ⟨i, rfl⟩ := hj'
          exact ⟨i, hj, rfl⟩
      map_rel_iff' := by
        intro t₁ t₂
        change t₁.1.map (simplexFaceEmb n s).toEmbedding ⊆
          t₂.1.map (simplexFaceEmb n s).toEmbedding ↔ t₁.1 ⊆ t₂.1
        exact Finset.map_subset_map }, fun _ => rfl⟩
  · intro x
    apply Subtype.ext; ext j
    simp only [simplexCells, simplexFaceIndex, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · intro hne
      have hjs : j ∈ s.1 := by
        by_contra hns
        exact hne (simplexFaceIndex_incl_apply_of_not_mem n s x hns)
      have hj' : j ∈ Set.range (simplexFaceEmb n s) := by rw [range_simplexFaceEmb]; exact hjs
      obtain ⟨i, rfl⟩ := hj'
      change (simplexFaceIndex.incl n s x).1 (simplexFaceEmb n s i) ≠ 0 at hne
      rw [simplexFaceIndex_incl_apply] at hne
      exact ⟨i, hne, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      change (simplexFaceIndex.incl n s x).1 (simplexFaceEmb n s i) ≠ 0
      rwa [simplexFaceIndex_incl_apply]
  · intro t
    change (t.1.map (simplexFaceEmb n s).toEmbedding).card - 1 = t.1.card - 1
    rw [Finset.card_map]
  · obtain ⟨T, hT⟩ := isCompactPolyhedron_stdSimplex (simplexFaceIndex.child n s)
    refine ⟨T, ?_, fun σ _ => ⟨(simplexInclLin n s).toAffineMap, fun x _ => rfl⟩⟩
    rintro _ ⟨x, rfl⟩
    exact hT ▸ x.2
  · have hne : Nonempty (stdSimplex ℝ (Fin (simplexFaceIndex.child n s + 1))) :=
      ⟨⟨Pi.single 0 1, ⟨fun i => by simp [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩⟩⟩
    let g : stdSimplex ℝ (Fin (n + 1)) → stdSimplex ℝ (Fin (simplexFaceIndex.child n s + 1)) :=
      fun y =>
        if hy : y ∈ (simplexCells n).closedFace s then
          ⟨fun i => y.1 (simplexFaceEmb n s i), ⟨fun i => y.2.1 _, by
            have hsupp : ∀ j, j ∉ s.1 → y.1 j = 0 := fun j hns => by
              by_contra hne
              exact hns (hy (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩))
            have h1 : ∑ j ∈ s.1, y.1 j = ∑ j : Fin (n + 1), y.1 j :=
              Finset.sum_subset (Finset.subset_univ _) fun j _ hns => hsupp j hns
            rw [y.2.2] at h1
            have hmap : Finset.univ.map (simplexFaceEmb n s).toEmbedding = s.1 := by
              ext j
              simp only [Finset.mem_map, Finset.mem_univ, true_and, RelEmbedding.coe_toEmbedding]
              simpa using Set.ext_iff.mp (range_simplexFaceEmb n s) j
            rw [← h1]
            conv_rhs => rw [← hmap]
            rw [Finset.sum_map]; rfl⟩⟩
        else Classical.arbitrary _
    refine ⟨g, fun x => ?_, ?_⟩
    · have hx : simplexFaceIndex.incl n s x ∈ (simplexCells n).closedFace s := by
        show Finset.univ.filter (fun j => (simplexFaceIndex.incl n s x).1 j ≠ 0) ⊆ s.1
        intro j hj
        by_contra hns
        exact (Finset.mem_filter.mp hj).2 (simplexFaceIndex_incl_apply_of_not_mem n s x hns)
      apply Subtype.ext; funext i
      simp only [g, dif_pos hx]
      exact simplexFaceIndex_incl_apply n s x i
    · obtain ⟨T, hT⟩ := isCompactPolyhedron_stdSimplex n
      refine ⟨T, ?_, fun σ _ => ⟨(simplexProjLin n s).toAffineMap, fun y _ => ?_⟩⟩
      · rintro _ ⟨y, rfl⟩
        exact hT ▸ y.1.2
      · simp only [g, dif_pos y.2]
        rfl

end ImplicitAtlas.Full.EQ.MFSimplex.Cells
