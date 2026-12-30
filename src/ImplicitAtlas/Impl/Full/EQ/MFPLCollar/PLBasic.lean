import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.PL

/-!
# Basic PL calculus helpers for the PL collar construction

Coordinate insertion/projection affine maps, compact polyhedra, polytope-halfspace intersections,
and PL gluing on compact polyhedra and via finite grids.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

/-! ### Coordinate insertion and projection affine maps -/

/-- Prepend a real coordinate `r` to a vector `v : Euc N`. -/
def ins {N : ℕ} (r : ℝ) (v : Euc N) : Euc (N + 1) := Fin.cons r v

lemma ins_injective {N : ℕ} {r₁ r₂ : ℝ} {v₁ v₂ : Euc N}
    (h : ins r₁ v₁ = ins r₂ v₂) : r₁ = r₂ ∧ v₁ = v₂ := by
  refine ⟨?_, funext fun i => ?_⟩
  · simpa [ins] using congrFun h 0
  · simpa [ins] using congrFun h i.succ

lemma ins_zero_apply {N : ℕ} (r : ℝ) (v : Euc N) : ins r v 0 = r := rfl

lemma tail_ins {N : ℕ} (r : ℝ) (v : Euc N) : Fin.tail (ins r v) = v := by
  funext i; rfl

lemma ins_head_tail {N : ℕ} (w : Euc (N + 1)) : ins (w 0) (Fin.tail w) = w := by
  funext i
  refine Fin.cases rfl (fun j => rfl) i

def ins0Aff (N : ℕ) : Euc N →ᵃ[ℝ] Euc (N + 1) :=
  LinearMap.toAffineMap
    { toFun := ins 0
      map_add' := fun x y => by funext i; refine Fin.cases (by simp [ins]) (fun j => rfl) i
      map_smul' := fun c x => by funext i; refine Fin.cases (by simp [ins]) (fun j => rfl) i }

def tailAff (N : ℕ) : Euc (N + 1) →ᵃ[ℝ] Euc N :=
  LinearMap.toAffineMap
    { toFun := Fin.tail
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def insAff {N : ℕ} (L : Euc N →ᵃ[ℝ] ℝ) : Euc N →ᵃ[ℝ] Euc (N + 1) where
  toFun x := ins (L x) x
  linear :=
    { toFun := fun v => ins (L.linear v) v
      map_add' := fun x y => by
        funext i; refine Fin.cases (by simp [ins]) (fun j => rfl) i
      map_smul' := fun c x => by
        funext i; refine Fin.cases (by simp [ins]) (fun j => rfl) i }
  map_vadd' p v := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    simpa [ins, vadd_eq_add] using L.map_vadd p v

def shiftCollarAff {N : ℕ} (L : Euc N →ᵃ[ℝ] ℝ) : Euc (N + 1) →ᵃ[ℝ] Euc (N + 1) where
  toFun w := ins (w 0 + L (Fin.tail w)) (Fin.tail w)
  linear :=
    { toFun := fun v => ins (v 0 + L.linear (Fin.tail v)) (Fin.tail v)
      map_add' := fun x y => by
        funext i
        refine Fin.cases ?_ (fun j => rfl) i
        have ht : Fin.tail (x + y) = Fin.tail x + Fin.tail y := rfl
        simp only [ins, Fin.cons_zero, Pi.add_apply, ht, map_add]
        ring
      map_smul' := fun c x => by
        funext i
        refine Fin.cases ?_ (fun j => rfl) i
        have ht : Fin.tail (c • x) = c • Fin.tail x := rfl
        simp only [ins, Fin.cons_zero, Pi.smul_apply, smul_eq_mul, ht, map_smul, RingHom.id_apply]
        ring }
  map_vadd' p v := by
    funext i
    refine Fin.cases ?_ (fun j => rfl) i
    have ht : Fin.tail (v + p) = Fin.tail v + Fin.tail p := rfl
    have hL : L (Fin.tail v + Fin.tail p) = L.linear (Fin.tail v) + L (Fin.tail p) := by
      simpa [vadd_eq_add] using L.map_vadd (Fin.tail p) (Fin.tail v)
    change (v 0 + p 0) + L (Fin.tail (v + p)) =
      (v 0 + L.linear (Fin.tail v)) + (p 0 + L (Fin.tail p))
    rw [ht, hL]; ring

lemma affineMap_apply_eq {a : ℕ} (L : Euc a →ᵃ[ℝ] ℝ) (z : Euc a) :
    L z = L.linear z + L 0 := by
  have h := L.map_vadd 0 z
  simpa [vadd_eq_add] using h

lemma affineMap_sum_smul {ι : Type*} {a : ℕ} (L : Euc a →ᵃ[ℝ] ℝ) (s : Finset ι)
    (w : ι → ℝ) (g : ι → Euc a) (hw1 : ∑ i ∈ s, w i = 1) :
    L (∑ i ∈ s, w i • g i) = ∑ i ∈ s, w i * L (g i) := by
  rw [affineMap_apply_eq, map_sum]
  have h1 : ∑ i ∈ s, L.linear (w i • g i) = ∑ i ∈ s, w i * L.linear (g i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  have h2 : ∑ i ∈ s, w i * L (g i) = ∑ i ∈ s, w i * L.linear (g i) + L 0 := by
    have h3 : ∀ i, w i * L (g i) = w i * L.linear (g i) + w i * L 0 := fun i => by
      rw [affineMap_apply_eq, mul_add]
    simp_rw [h3, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
  rw [h1, h2]

/-! ### Compact polyhedra and polytopes -/

lemma isCompactPolyhedron_empty (N : ℕ) : IsCompactPolyhedron (∅ : Set (Euc N)) :=
  ⟨∅, by simp⟩

lemma isCompactPolyhedron_union {N : ℕ} {A B : Set (Euc N)}
    (hA : IsCompactPolyhedron A) (hB : IsCompactPolyhedron B) :
    IsCompactPolyhedron (A ∪ B) := by
  obtain ⟨TA, rfl⟩ := hA
  obtain ⟨TB, rfl⟩ := hB
  refine ⟨TA ∪ TB, ?_⟩
  ext x
  simp only [mem_union, mem_iUnion, Finset.mem_union]
  constructor
  · rintro (⟨σ, hσ, hx⟩ | ⟨σ, hσ, hx⟩)
    · exact ⟨σ, Or.inl hσ, hx⟩
    · exact ⟨σ, Or.inr hσ, hx⟩
  · rintro ⟨σ, hσ | hσ, hx⟩
    · exact Or.inl ⟨σ, hσ, hx⟩
    · exact Or.inr ⟨σ, hσ, hx⟩

lemma isCompactPolyhedron_biUnion {N : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Set (Euc N))
    (hf : ∀ i ∈ s, IsCompactPolyhedron (f i)) :
    IsCompactPolyhedron (⋃ i ∈ s, f i) := by
  choose T hT using hf
  refine ⟨s.attach.biUnion fun i => T i.1 i.2, ?_⟩
  ext x
  simp only [mem_iUnion, Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨i, hi, hxi⟩
    have h1 := hT i hi ▸ hxi
    simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hxσ⟩ := h1
    exact ⟨σ, ⟨i, hi, hσ⟩, hxσ⟩
  · rintro ⟨σ, ⟨i, hi, hσ⟩, hxσ⟩
    exact ⟨i, hi, hT i hi ▸ mem_biUnion hσ hxσ⟩

lemma isCompactPolyhedron_isCompact {N : ℕ} {P : Set (Euc N)} (hP : IsCompactPolyhedron P) :
    IsCompact P := by
  obtain ⟨T, rfl⟩ := hP
  exact T.finite_toSet.isCompact_biUnion fun σ _ => σ.finite_toSet.isCompact_convexHull

lemma exists_polytope_box {a : ℕ} (lo hi : Euc a) (h : ∀ i, lo i ≤ hi i) :
    ∃ A : Finset (Euc a), convexHull ℝ (A : Set (Euc a)) =
      Set.univ.pi fun i => Icc (lo i) (hi i) := by
  have hfin : (Set.univ.pi fun i => ({lo i, hi i} : Set ℝ)).Finite :=
    Set.Finite.pi fun i => (Set.finite_singleton (hi i)).insert (lo i)
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset, convexHull_pi]
  have hseg : ∀ i, convexHull ℝ ({lo i, hi i} : Set ℝ) = Icc (lo i) (hi i) := fun i => by
    rw [convexHull_pair, segment_eq_Icc (h i)]
  simp_rw [hseg]

/-- Intersecting a polytope with a closed half-space `{x | L x ≤ 0}` yields a polytope. -/
lemma exists_polytope_inter_nonpos {a : ℕ} (A : Finset (Euc a)) (L : Euc a →ᵃ[ℝ] ℝ) :
    ∃ C : Finset (Euc a), convexHull ℝ (C : Set (Euc a)) =
      {x | x ∈ convexHull ℝ (A : Set (Euc a)) ∧ L x ≤ 0} := by
  set M : ℝ := 1 + ∑ v ∈ A, |L v| with hMdef
  have hM : 0 < M := by
    have : 0 ≤ ∑ v ∈ A, |L v| := Finset.sum_nonneg fun v _ => abs_nonneg _
    linarith
  let L1 : Euc a →ᵃ[ℝ] Euc 1 :=
    { toFun := fun x _ => L x
      linear :=
        { toFun := fun v _ => L.linear v
          map_add' := fun x y => by funext _; exact L.linear.map_add x y
          map_smul' := fun c x => by funext _; exact L.linear.map_smul c x }
      map_vadd' := fun p v => by funext _; exact L.map_vadd p v }
  let B : Finset (Euc 1) := {fun _ => -M, fun _ => 0}
  obtain ⟨C, hC⟩ := exists_polytope_inter_preimage A B L1
  refine ⟨C, ?_⟩
  rw [hC]
  ext x
  simp only [mem_setOf_eq]
  have hB : convexHull ℝ (B : Set (Euc 1)) = {y : Euc 1 | y 0 ∈ Icc (-M) 0} := by
    have hbox : convexHull ℝ (B : Set (Euc 1)) = Set.univ.pi fun _ : Fin 1 => Icc (-M) 0 := by
      have : (B : Set (Euc 1)) = Set.univ.pi fun _ : Fin 1 => ({-M, 0} : Set ℝ) := by
        ext y
        simp only [B, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
          mem_univ_pi]
        constructor
        · rintro (rfl | rfl) i <;> simp
        · intro hy
          rcases hy 0 with h0 | h0
          · left; funext i; fin_cases i; exact h0
          · right; funext i; fin_cases i; exact h0
      rw [this, convexHull_pi]
      have hseg : convexHull ℝ ({-M, 0} : Set ℝ) = Icc (-M) 0 := by
        rw [convexHull_pair, segment_eq_Icc (by linarith)]
      simp_rw [hseg]
    rw [hbox]
    ext y
    simp only [mem_univ_pi, mem_setOf_eq]
    exact ⟨fun hy => hy 0, fun hy i => by fin_cases i; exact hy⟩
  rw [hB]
  simp only [mem_setOf_eq, L1, AffineMap.coe_mk, mem_Icc]
  constructor
  · rintro ⟨hx, -, hle⟩; exact ⟨hx, hle⟩
  · rintro ⟨hx, hle⟩
    refine ⟨hx, ?_, hle⟩
    obtain ⟨w, hw0, hw1, hwx⟩ := (mem_convexHull_iff_weights A x).1 hx
    have hLx : L x = ∑ v ∈ A, w v * L v := by
      rw [← hwx]
      exact affineMap_sum_smul L A w id hw1
    rw [hLx]
    have h1 : -(∑ v ∈ A, |L v|) ≤ ∑ v ∈ A, w v * L v := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun v hv => ?_
      have hwv1 : w v ≤ 1 := by
        calc w v ≤ ∑ u ∈ A, w u := Finset.single_le_sum (fun u hu => hw0 u hu) hv
          _ = 1 := hw1
      have hneg : -|L v| ≤ L v := neg_abs_le (L v)
      nlinarith [hw0 v hv, abs_nonneg (L v)]
    linarith

lemma isCompactPolyhedron_affine_image {a b : ℕ} {P : Set (Euc a)}
    (hP : IsCompactPolyhedron P) (L : Euc a →ᵃ[ℝ] Euc b) :
    IsCompactPolyhedron (L '' P) := by
  obtain ⟨T, rfl⟩ := hP
  refine ⟨T.image (Finset.image L), ?_⟩
  ext y
  simp only [mem_image, mem_iUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, ⟨σ, hσ, hx⟩, rfl⟩
    refine ⟨σ.image L, ⟨σ, hσ, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull]
    exact ⟨x, hx, rfl⟩
  · rintro ⟨τ, ⟨σ, hσ, rfl⟩, hy⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, ⟨σ, hσ, hx⟩, rfl⟩

/-! ### PL map helpers and gluing -/

lemma isPLMap_affine {a b : ℕ} {P : Set (Euc a)} (hP : IsCompactPolyhedron P)
    (L : Euc a →ᵃ[ℝ] Euc b) :
    IsPLMap (Subtype.val : P → Euc a) (fun x => L x.1) := by
  obtain ⟨T, hT⟩ := hP
  refine ⟨T, ?_, fun σ _ => ⟨L, fun _ _ => rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hT ▸ x.2

lemma isPLMap_restrict {a b : ℕ} {S T : Set (Euc a)} (hST : S ⊆ T) {f : Euc a → Euc b}
    (hf : IsPLMap (Subtype.val : T → Euc a) (fun x => f x.1)) :
    IsPLMap (Subtype.val : S → Euc a) (fun x => f x.1) := by
  obtain ⟨P, hcov, haff⟩ := hf
  refine ⟨P, fun _ ⟨x, hx⟩ => hx ▸ hcov ⟨⟨x.1, hST x.2⟩, rfl⟩, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := haff σ hσ
  exact ⟨L, fun x hx => hL ⟨x.1, hST x.2⟩ hx⟩

/-- Refine a PL cover of a compact polyhedron so every polytope lies inside the polyhedron. -/
lemma isPLMap_exact_cover {a b : ℕ} {A : Set (Euc a)} (hA : IsCompactPolyhedron A)
    {f : Euc a → Euc b} (hf : IsPLMap (Subtype.val : A → Euc a) (fun x => f x.1)) :
    ∃ T : Finset (Finset (Euc a)),
      A = ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc a)) ∧
      ∀ σ ∈ T, ∃ L : Euc a →ᵃ[ℝ] Euc b, ∀ x ∈ convexHull ℝ (σ : Set (Euc a)), f x = L x := by
  obtain ⟨TA, hTA⟩ := hA
  obtain ⟨Tf, hcov, haff⟩ := hf
  choose L hL using haff
  choose C hC using fun p : Finset (Euc a) × {τ // τ ∈ Tf} =>
    exists_polytope_inter_preimage p.1 p.2.1 (AffineMap.id ℝ (Euc a))
  refine ⟨(TA ×ˢ Tf.attach).image C, ?_, ?_⟩
  · ext x
    simp only [mem_iUnion, Finset.mem_image, Finset.mem_product, Finset.mem_attach, and_true]
    constructor
    · intro hxA
      have h1 : x ∈ ⋃ σ ∈ TA, convexHull ℝ (σ : Set (Euc a)) := hTA ▸ hxA
      simp only [mem_iUnion] at h1
      obtain ⟨σ, hσ, hxσ⟩ := h1
      have h2 := hcov ⟨⟨x, hxA⟩, rfl⟩
      simp only [mem_iUnion] at h2
      obtain ⟨τ, hτ, hxτ⟩ := h2
      refine ⟨C (σ, ⟨τ, hτ⟩), ⟨(σ, ⟨τ, hτ⟩), hσ, rfl⟩, ?_⟩
      rw [hC]
      exact ⟨hxσ, hxτ⟩
    · rintro ⟨ρ, ⟨⟨σ, ⟨τ, hτ⟩⟩, hσ, rfl⟩, hxρ⟩
      rw [hC] at hxρ
      rw [hTA]
      exact mem_biUnion hσ hxρ.1
  · intro ρ hρ
    obtain ⟨⟨σ, ⟨τ, hτ⟩⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    have hσ : σ ∈ TA := (Finset.mem_product.1 hp).1
    refine ⟨L τ hτ, fun x hx => ?_⟩
    rw [hC] at hx
    have hxA : x ∈ A := hTA ▸ mem_biUnion hσ hx.1
    exact hL τ hτ ⟨x, hxA⟩ hx.2

/-- Universal PL gluing lemma on a union of two compact polyhedra. -/
lemma isPLMap_glue_poly {a b : ℕ} {A B : Set (Euc a)}
    (hA : IsCompactPolyhedron A) (hB : IsCompactPolyhedron B) {f : Euc a → Euc b}
    (hfA : IsPLMap (Subtype.val : A → Euc a) (fun x => f x.1))
    (hfB : IsPLMap (Subtype.val : B → Euc a) (fun x => f x.1)) :
    IsPLMap (Subtype.val : (A ∪ B : Set (Euc a)) → Euc a) (fun x => f x.1) := by
  obtain ⟨TA, hTA, hLA⟩ := isPLMap_exact_cover hA hfA
  obtain ⟨TB, hTB, hLB⟩ := isPLMap_exact_cover hB hfB
  refine ⟨TA ∪ TB, ?_, ?_⟩
  · rintro _ ⟨⟨x, hx⟩, rfl⟩
    rcases hx with hxA | hxB
    · have h1 := hTA ▸ hxA
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨σ, hσ, hxσ⟩ := h1
      exact ⟨σ, Finset.mem_union_left _ hσ, hxσ⟩
    · have h1 := hTB ▸ hxB
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨σ, hσ, hxσ⟩ := h1
      exact ⟨σ, Finset.mem_union_right _ hσ, hxσ⟩
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨L, hL⟩ := hLA σ h
      exact ⟨L, fun x hx => hL x.1 hx⟩
    · obtain ⟨L, hL⟩ := hLB σ h
      exact ⟨L, fun x hx => hL x.1 hx⟩

/-- Grid-based PL gluing: if `f` is PL on a compact polyhedron `K₂ ⊆ P` and equals an affine map
`L₀` on `P \ K₁` where `K₁` and `P \ K₂` are separated by `δ > 0`, then `f` is PL on `P`. -/
lemma isPLMap_glue_grid {a b : ℕ} {P K₁ K₂ : Set (Euc a)}
    (hP : IsCompactPolyhedron P) (hK₂ : IsCompactPolyhedron K₂)
    {δ : ℝ} (hδ : 0 < δ) (hsep : ∀ x ∈ K₁, ∀ y ∈ P \ K₂, δ ≤ ‖x - y‖)
    {f : Euc a → Euc b} {L₀ : Euc a →ᵃ[ℝ] Euc b}
    (hfK₂ : IsPLMap (Subtype.val : K₂ → Euc a) (fun x => f x.1))
    (hfOut : ∀ x ∈ P \ K₁, f x = L₀ x) :
    IsPLMap (Subtype.val : P → Euc a) (fun x => f x.1) := by
  obtain ⟨TP, hTP⟩ := hP
  obtain ⟨TK, hTK, hLK⟩ := isPLMap_exact_cover hK₂ hfK₂
  have hPcomp : IsCompact P := isCompactPolyhedron_isCompact ⟨TP, hTP⟩
  obtain ⟨R, hR⟩ := hPcomp.isBounded.subset_closedBall (0 : Euc a)
  set R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le one_pos (le_max_right _ _)
  set s : ℝ := δ / 2 with hsdef
  have hs : 0 < s := half_pos hδ
  obtain ⟨M, hM⟩ := exists_nat_gt (R' / s)
  have hMs : R' < (M : ℝ) * s := (div_lt_iff₀ hs).1 hM
  let loCell : (Fin a → Fin (2 * M)) → Euc a := fun idx i => ((idx i : ℕ) : ℝ) * s - (M : ℝ) * s
  let hiCell : (Fin a → Fin (2 * M)) → Euc a := fun idx i => (((idx i : ℕ) + 1 : ℕ) : ℝ) * s - (M : ℝ) * s
  have hcell_le : ∀ idx i, loCell idx i ≤ hiCell idx i := fun idx i => by
    simp only [loCell, hiCell, Nat.cast_add, Nat.cast_one]; linarith
  choose boxV hboxV using fun idx => exists_polytope_box (loCell idx) (hiCell idx) (hcell_le idx)
  choose interV hinterV using fun p : Finset (Euc a) × (Fin a → Fin (2 * M)) =>
    exists_polytope_inter_preimage p.1 (boxV p.2) (AffineMap.id ℝ (Euc a))
  let allCells : Finset (Finset (Euc a)) := (TP ×ˢ Finset.univ).image interV
  let outCells : Finset (Finset (Euc a)) :=
    allCells.filter fun ρ => (convexHull ℝ (ρ : Set (Euc a)) ∩ K₁) = ∅
  refine ⟨TK ∪ outCells, ?_, ?_⟩
  · rintro _ ⟨⟨x, hxP⟩, rfl⟩
    by_cases hxK₂ : x ∈ K₂
    · have h1 := hTK ▸ hxK₂
      simp only [mem_iUnion] at h1 ⊢
      obtain ⟨σ, hσ, hxσ⟩ := h1
      exact ⟨σ, Finset.mem_union_left _ hσ, hxσ⟩
    · have h1 : x ∈ ⋃ σ ∈ TP, convexHull ℝ (σ : Set (Euc a)) := hTP ▸ hxP
      simp only [mem_iUnion] at h1
      obtain ⟨σ, hσ, hxσ⟩ := h1
      have hnorm : ‖x‖ ≤ R' := le_trans (by simpa [mem_closedBall_zero_iff] using hR hxP) (le_max_left _ _)
      have hidx : ∀ i : Fin a, ∃ k : Fin (2 * M),
          ((k : ℕ) : ℝ) * s - (M : ℝ) * s ≤ x i ∧ x i ≤ (((k : ℕ) + 1 : ℕ) : ℝ) * s - (M : ℝ) * s := by
        intro i
        have hxi : |x i| ≤ R' := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i) hnorm
        have hxi_lo : -(M : ℝ) * s ≤ x i := by linarith [(abs_le.1 hxi).1]
        have hxi_hi : x i < (M : ℝ) * s := by linarith [(abs_le.1 hxi).2]
        let t : ℝ := (x i + (M : ℝ) * s) / s
        have ht0 : 0 ≤ t := div_nonneg (by linarith) hs.le
        have htM : t < (2 * M : ℕ) := by
          push_cast; rw [div_lt_iff₀ hs]; linarith
        let n : ℕ := Nat.floor t
        have hnM : n < 2 * M := (Nat.floor_lt ht0).2 htM
        refine ⟨⟨n, hnM⟩, ?_, ?_⟩
        · have := (le_div_iff₀ hs).1 (Nat.floor_le ht0); linarith
        · have := (div_lt_iff₀ hs).1 (Nat.lt_floor_add_one t); push_cast; linarith
      choose idx hidx using hidx
      let ρ := interV (σ, idx)
      have hxρ : x ∈ convexHull ℝ (ρ : Set (Euc a)) := by
        rw [hinterV, hboxV]
        exact ⟨hxσ, fun i _ => hidx i⟩
      have hdisj : convexHull ℝ (ρ : Set (Euc a)) ∩ K₁ = ∅ := by
        rw [eq_empty_iff_forall_not_mem]
        rintro z ⟨hzρ, hzK₁⟩
        rw [hinterV, hboxV] at hzρ
        have hdist : ‖z - x‖ ≤ s := by
          refine (pi_norm_le_iff_of_nonneg hs.le).2 fun i => ?_
          have hzi := hzρ.2 i (mem_univ i)
          have hxi := hidx i
          simp only [AffineMap.id_apply, mem_Icc, loCell, hiCell, Nat.cast_add, Nat.cast_one] at hzi
          simp only [Nat.cast_add, Nat.cast_one] at hxi
          rw [Real.norm_eq_abs, Pi.sub_apply, abs_le]
          constructor <;> linarith
        have hge := hsep z hzK₁ x ⟨hxP, hxK₂⟩
        linarith
      have hρmem : ρ ∈ outCells := Finset.mem_filter.2
        ⟨Finset.mem_image.2 ⟨(σ, idx), Finset.mem_product.2 ⟨hσ, Finset.mem_univ _⟩, rfl⟩, hdisj⟩
      exact mem_biUnion (Finset.mem_union_right _ hρmem) hxρ
  · intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h
    · obtain ⟨L, hL⟩ := hLK ρ h
      exact ⟨L, fun x hx => hL x.1 hx⟩
    · have hdisj := (Finset.mem_filter.1 h).2
      refine ⟨L₀, fun x hx => hfOut x.1 ⟨x.2, fun hxK₁ => ?_⟩⟩
      have : x.1 ∈ convexHull ℝ (ρ : Set (Euc a)) ∩ K₁ := ⟨hx, hxK₁⟩
      rw [hdisj] at this
      exact this

end ImplicitAtlas.Full.EQ.MFPLCollar

end
