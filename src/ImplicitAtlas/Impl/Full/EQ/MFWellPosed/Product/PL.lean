import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

/-!
# A small piecewise-linear calculus for the definitions of `ManifoldFaces`

The PL notions of Pardon §8.7.1 are used through `IsCompactPolyhedron` (finite union of
polytopes), `IsPLMap` (affine on each of finitely many polytopes) and `PLEquiv`.  Here:

* the part of a polytope mapped into a polytope by an affine map is a polytope;
* PL maps compose, are continuous for the induced topology, and carry compact polyhedra to
  compact polyhedra;
* `PLEquiv.refl`, `PLEquiv.symm`, `PLEquiv.trans`.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFWellPosed.Product.PL

open Classical

/-! ### Polytopes -/

section Polytope

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- `w` are barycentric weights of `x` on the finite set `A`. -/
def IsWeights (A : Finset E) (x : E) (w : E → ℝ) : Prop :=
  (∀ a ∈ A, 0 ≤ w a) ∧ ∑ a ∈ A, w a = 1 ∧ ∑ a ∈ A, w a • a = x

theorem mem_convexHull_iff_weights (A : Finset E) (x : E) :
    x ∈ convexHull ℝ (A : Set E) ↔ ∃ w, IsWeights A x w := by
  rw [Finset.convexHull_eq]
  constructor
  · rintro ⟨w, h0, h1, h2⟩
    refine ⟨w, h0, h1, ?_⟩
    rwa [Finset.centerMass_eq_of_sum_1 _ _ h1] at h2
  · rintro ⟨w, h0, h1, h2⟩
    refine ⟨w, h0, h1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ h1]
    exact h2

/-- The points of `A` which carry positive weight in some representation of `x`. -/
def weightSupport (A : Finset E) (x : E) : Finset E :=
  A.filter fun a => ∃ w, IsWeights A x w ∧ 0 < w a

/-- A point of the hull has a representation whose support is exactly `weightSupport`. -/
theorem exists_full_weights (A : Finset E) (x : E) (hx : x ∈ convexHull ℝ (A : Set E)) :
    ∃ w, IsWeights A x w ∧ ∀ a ∈ A, (0 < w a ↔ a ∈ weightSupport A x) := by
  obtain ⟨w₀, hw₀⟩ := (mem_convexHull_iff_weights A x).1 hx
  set S := weightSupport A x with hS
  have hmem : ∀ a ∈ S, ∃ w, IsWeights A x w ∧ 0 < w a := by
    intro a ha
    exact (Finset.mem_filter.1 ha).2
  choose W hW hWpos using hmem
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hz : ∀ a ∈ A, w₀ a = 0 := by
      intro a ha
      by_contra hne
      have hpos : 0 < w₀ a := lt_of_le_of_ne (hw₀.1 a ha) (Ne.symm hne)
      have : a ∈ S := Finset.mem_filter.2 ⟨ha, w₀, hw₀, hpos⟩
      rw [h] at this
      exact absurd this (Finset.not_mem_empty a)
    have h1 := hw₀.2.1
    rw [Finset.sum_eq_zero hz] at h1
    exact zero_ne_one h1
  set N : ℝ := (S.card : ℝ) with hN
  have hNpos : 0 < N := by
    rw [hN]
    exact_mod_cast hSne.card_pos
  let w : E → ℝ := fun b => N⁻¹ * ∑ a ∈ S.attach, W a.1 a.2 b
  have hnn : ∀ b ∈ A, 0 ≤ w b := by
    intro b hb
    exact mul_nonneg (inv_nonneg.2 hNpos.le)
      (Finset.sum_nonneg fun a _ => (hW a.1 a.2).1 b hb)
  have hsum : ∑ b ∈ A, w b = 1 := by
    simp only [w]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have : ∑ a ∈ S.attach, ∑ b ∈ A, W a.1 a.2 b = N := by
      rw [Finset.sum_congr rfl fun a _ => (hW a.1 a.2).2.1]
      simp [hN]
    rw [this, inv_mul_cancel₀ hNpos.ne']
  have hpt : ∑ b ∈ A, w b • b = x := by
    have h1 : ∀ b : E, w b • b = N⁻¹ • ∑ a ∈ S.attach, W a.1 a.2 b • b := by
      intro b
      simp only [w]
      rw [mul_smul, Finset.sum_smul]
    rw [Finset.sum_congr rfl fun b _ => h1 b, ← Finset.smul_sum, Finset.sum_comm,
      Finset.sum_congr rfl fun a _ => (hW a.1 a.2).2.2]
    rw [Finset.sum_const, Finset.card_attach, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← hN,
      inv_mul_cancel₀ hNpos.ne', one_smul]
  refine ⟨w, ⟨hnn, hsum, hpt⟩, fun a ha => ⟨fun h => Finset.mem_filter.2 ⟨ha, w, ⟨hnn, hsum, hpt⟩, h⟩,
    fun h => ?_⟩⟩
  have hle : W a h a ≤ ∑ a' ∈ S.attach, W a'.1 a'.2 a :=
    Finset.single_le_sum (f := fun a' : {a' // a' ∈ S} => W a'.1 a'.2 a)
      (fun a' _ => (hW a'.1 a'.2).1 a ha) (Finset.mem_attach S ⟨a, h⟩)
  exact mul_pos (inv_pos.2 hNpos) (lt_of_lt_of_le (hWpos a h) hle)

/-- Two points of the hull with the same weight support: the segment from the second to the
first can be prolonged inside the hull. -/
theorem exists_extrapolate (A : Finset E) (x y : E) (hx : x ∈ convexHull ℝ (A : Set E))
    (hy : y ∈ convexHull ℝ (A : Set E)) (h : weightSupport A x = weightSupport A y) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • (x - y) ∈ convexHull ℝ (A : Set E) := by
  obtain ⟨w, hw, hws⟩ := exists_full_weights A x hx
  obtain ⟨v, hv, hvs⟩ := exists_full_weights A y hy
  set K : ℝ := ∑ a ∈ A, |w a - v a| / w a with hK
  have hKnn : 0 ≤ K := by
    refine Finset.sum_nonneg fun a ha => div_nonneg (abs_nonneg _) (hw.1 a ha)
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨(K + 1)⁻¹, inv_pos.2 hK1, fun t ht htε => ?_⟩
  refine (mem_convexHull_iff_weights A _).2 ⟨fun a => w a + t * (w a - v a), ?_, ?_, ?_⟩
  · intro a ha
    rcases lt_or_eq_of_le (hw.1 a ha) with hpos | hzero
    · have hle : |w a - v a| / w a ≤ K :=
        Finset.single_le_sum (f := fun a => |w a - v a| / w a)
          (fun b hb => div_nonneg (abs_nonneg _) (hw.1 b hb)) ha
      have h2 : |w a - v a| ≤ (K + 1) * w a := by
        have := (div_le_iff₀ hpos).1 hle
        nlinarith
      have h3 : t * |w a - v a| ≤ w a := by
        calc t * |w a - v a| ≤ (K + 1)⁻¹ * ((K + 1) * w a) :=
              mul_le_mul htε h2 (abs_nonneg _) (inv_nonneg.2 hK1.le)
          _ = w a := by rw [← mul_assoc, inv_mul_cancel₀ hK1.ne', one_mul]
      have h4 : -(t * |w a - v a|) ≤ t * (w a - v a) := by
        rw [← mul_neg]
        exact mul_le_mul_of_nonneg_left (neg_abs_le _) ht
      show 0 ≤ w a + t * (w a - v a)
      linarith
    · have hn : a ∉ weightSupport A x := by
        intro hc
        have := (hws a ha).2 hc
        linarith
      have hva : v a = 0 := by
        by_contra hne
        have hpos : 0 < v a := lt_of_le_of_ne (hv.1 a ha) (Ne.symm hne)
        exact hn (h ▸ (hvs a ha).1 hpos)
      show 0 ≤ w a + t * (w a - v a)
      rw [← hzero, hva]
      simp
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw.2.1, hv.2.1]
    ring
  · have h1 : ∀ a : E, (w a + t * (w a - v a)) • a = w a • a + t • (w a • a - v a • a) := by
      intro a
      rw [add_smul, mul_smul, sub_smul]
    rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_add_distrib, ← Finset.smul_sum,
      Finset.sum_sub_distrib, hw.2.2, hv.2.2]

end Polytope

/-- The part of a polytope which an affine map carries into a polytope is a polytope. -/
theorem exists_polytope_inter_preimage {a b : ℕ} (A : Finset (Euc a)) (B : Finset (Euc b))
    (L : Euc a →ᵃ[ℝ] Euc b) :
    ∃ C : Finset (Euc a), convexHull ℝ (C : Set (Euc a)) =
      {x | x ∈ convexHull ℝ (A : Set (Euc a)) ∧ L x ∈ convexHull ℝ (B : Set (Euc b))} := by
  set K : Set (Euc a) :=
    {x | x ∈ convexHull ℝ (A : Set (Euc a)) ∧ L x ∈ convexHull ℝ (B : Set (Euc b))} with hK
  have hKc : IsCompact K := by
    refine IsCompact.inter_right (A.finite_toSet.isCompact_convexHull) ?_
    exact ((B.finite_toSet.isCompact_convexHull).isClosed).preimage
      L.continuous_of_finiteDimensional
  have hKv : Convex ℝ K :=
    (convex_convexHull ℝ (A : Set (Euc a))).inter
      ((convex_convexHull ℝ (B : Set (Euc b))).affine_preimage L)
  have hfin : (K.extremePoints ℝ).Finite := by
    refine Set.Finite.of_finite_image
      (f := fun x => (weightSupport A x, weightSupport B (L x))) ?_ ?_
    · refine Set.Finite.subset
        ((A.powerset ×ˢ B.powerset).finite_toSet) ?_
      rintro _ ⟨x, _, rfl⟩
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_powerset]
      exact ⟨Finset.filter_subset _ _, Finset.filter_subset _ _⟩
    · intro x hx y hy hxy
      simp only [Prod.mk.injEq] at hxy
      obtain ⟨h1, h2⟩ := hxy
      rw [mem_extremePoints] at hx hy
      obtain ⟨ε₁, hε₁, H1⟩ := exists_extrapolate A x y hx.1.1 hy.1.1 h1
      obtain ⟨ε₂, hε₂, H2⟩ := exists_extrapolate B (L x) (L y) hx.1.2 hy.1.2 h2
      set t : ℝ := min (min ε₁ ε₂) 1 with ht
      have htpos : 0 < t := lt_min (lt_min hε₁ hε₂) one_pos
      have ht1 : t ≤ 1 := min_le_right _ _
      have hz : x + t • (x - y) ∈ K := by
        refine ⟨H1 t htpos.le ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
        have hL : L (x + t • (x - y)) = L x + t • (L x - L y) := by
          have hd := L.decomp
          have e : ∀ z, L z = L.linear z + L 0 := fun z => by
            conv_lhs => rw [hd]
            rfl
          rw [e (x + t • (x - y)), e x, e y, map_add, map_smul, map_sub]
          module
        rw [hL]
        exact H2 t htpos.le ((min_le_left _ _).trans (min_le_right _ _))
      have hz' : (1 - t) • x + t • y ∈ K :=
        hKv hx.1 hy.1 (by linarith) htpos.le (by ring)
      have hseg : x ∈ openSegment ℝ (x + t • (x - y)) ((1 - t) • x + t • y) := by
        refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
        module
      have h := (hx.2 _ hz _ hz' hseg).1
      have h3 : t • (x - y) = 0 := by
        have := congrArg (fun z => z - x) h
        simpa using this
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 htpos.ne'
      · exact sub_eq_zero.1 h4
  refine ⟨hfin.toFinset, ?_⟩
  rw [Set.Finite.coe_toFinset]
  have h := closure_convexHull_extremePoints hKc hKv
  rwa [(hfin.isCompact_convexHull).isClosed.closure_eq] at h

/-! ### PL maps -/

section PLMaps

variable {X Y : Type*} {a b c : ℕ}

/-- The identity of a compact polyhedron is PL. -/
theorem isPLMap_val {P : Set (Euc a)} (hP : IsCompactPolyhedron P) :
    IsPLMap (Subtype.val : P → Euc a) (Subtype.val : P → Euc a) := by
  obtain ⟨T, hT⟩ := hP
  refine ⟨T, ?_, fun σ _ => ⟨AffineMap.id ℝ (Euc a), fun _ _ => rfl⟩⟩
  rintro _ ⟨x, rfl⟩
  exact hT ▸ x.2

theorem IsPLMap.comp {e : X → Euc a} {h : X → Y} {e' : Y → Euc b} {g : Y → Euc c}
    (hh : IsPLMap e (fun x => e' (h x))) (hg : IsPLMap e' g) :
    IsPLMap e (fun x => g (h x)) := by
  obtain ⟨T, hcov, hT⟩ := hh
  obtain ⟨T', hcov', hT'⟩ := hg
  choose L hL using hT
  have hC : ∀ p : {σ // σ ∈ T} × Finset (Euc b), ∃ C : Finset (Euc a),
      convexHull ℝ (C : Set (Euc a)) = {x | x ∈ convexHull ℝ (p.1.1 : Set (Euc a)) ∧
        L p.1.1 p.1.2 x ∈ convexHull ℝ (p.2 : Set (Euc b))} :=
    fun p => exists_polytope_inter_preimage p.1.1 p.2 (L p.1.1 p.1.2)
  choose C hC using hC
  refine ⟨(T.attach ×ˢ T').image C, ?_, ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ := hy
    have h1 := hcov (mem_range_self x)
    simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hx⟩ := h1
    have h2 := hcov' (mem_range_self (h x))
    simp only [mem_iUnion] at h2
    obtain ⟨τ, hτ, hy⟩ := h2
    have h3 : e' (h x) = L σ hσ (e x) := hL σ hσ x hx
    simp only [mem_iUnion]
    refine ⟨C (⟨σ, hσ⟩, τ), Finset.mem_image.2 ⟨(⟨σ, hσ⟩, τ),
      Finset.mem_product.2 ⟨Finset.mem_attach _ _, hτ⟩, rfl⟩, ?_⟩
    rw [hC]
    exact ⟨hx, h3 ▸ hy⟩
  · intro ρ hρ
    obtain ⟨⟨⟨σ, hσ⟩, τ⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    have hτ := (Finset.mem_product.1 hp).2
    obtain ⟨M, hM⟩ := hT' τ hτ
    refine ⟨M.comp (L σ hσ), fun x hx => ?_⟩
    rw [hC] at hx
    have h3 : e' (h x) = L σ hσ (e x) := hL σ hσ x hx.1
    show g (h x) = M (L σ hσ (e x))
    rw [hM (h x) (h3 ▸ hx.2), h3]

/-- A PL map is continuous for the topology induced by the embedding. -/
theorem IsPLMap.continuous_induced {e : X → Euc a} {f : X → Euc b} (hf : IsPLMap e f) :
    @Continuous X (Euc b) (TopologicalSpace.induced e inferInstance) _ f := by
  letI : TopologicalSpace X := TopologicalSpace.induced e inferInstance
  have he : Continuous e := continuous_induced_dom
  obtain ⟨T, hcov, hT⟩ := hf
  refine LocallyFinite.continuous (f := fun σ : {σ // σ ∈ T} =>
    e ⁻¹' convexHull ℝ (σ.1 : Set (Euc a))) (locallyFinite_of_finite _) ?_ (fun σ => ?_)
    (fun σ => ?_)
  · refine eq_univ_of_forall fun x => ?_
    have h1 := hcov (mem_range_self x)
    simp only [mem_iUnion] at h1 ⊢
    obtain ⟨σ, hσ, hx⟩ := h1
    exact ⟨⟨σ, hσ⟩, hx⟩
  · exact ((σ.1.finite_toSet.isCompact_convexHull).isClosed).preimage he
  · obtain ⟨L, hL⟩ := hT σ.1 σ.2
    exact ((L.continuous_of_finiteDimensional.comp he).continuousOn).congr fun x hx => hL x hx

/-- The image of a compact polyhedron under a PL map is a compact polyhedron. -/
theorem isCompactPolyhedron_range {P : Set (Euc a)} (hP : IsCompactPolyhedron P)
    {f : P → Euc b} (hf : IsPLMap (Subtype.val : P → Euc a) f) :
    IsCompactPolyhedron (range f) := by
  obtain ⟨T, hcov, hT⟩ := hf
  obtain ⟨TP, hTP⟩ := hP
  choose L hL using hT
  have hC : ∀ p : {σ // σ ∈ T} × Finset (Euc a), ∃ C : Finset (Euc a),
      convexHull ℝ (C : Set (Euc a)) = {x | x ∈ convexHull ℝ (p.1.1 : Set (Euc a)) ∧
        AffineMap.id ℝ (Euc a) x ∈ convexHull ℝ (p.2 : Set (Euc a))} :=
    fun p => exists_polytope_inter_preimage p.1.1 p.2 (AffineMap.id ℝ (Euc a))
  choose C hC using hC
  refine ⟨(T.attach ×ˢ TP).image fun p => (C p).image (L p.1.1 p.1.2), ?_⟩
  ext y
  simp only [mem_iUnion]
  constructor
  · rintro ⟨x, rfl⟩
    have h1 := hcov (mem_range_self x)
    simp only [mem_iUnion, Subtype.range_coe_subtype, setOf_mem_eq] at h1
    obtain ⟨σ, hσ, hx⟩ := h1
    have h2 : x.1 ∈ ⋃ ρ ∈ TP, convexHull ℝ (ρ : Set (Euc a)) := hTP ▸ x.2
    simp only [mem_iUnion] at h2
    obtain ⟨ρ, hρ, hx'⟩ := h2
    refine ⟨(C (⟨σ, hσ⟩, ρ)).image (L σ hσ), Finset.mem_image.2 ⟨(⟨σ, hσ⟩, ρ),
      Finset.mem_product.2 ⟨Finset.mem_attach _ _, hρ⟩, rfl⟩, ?_⟩
    rw [Finset.coe_image, ← AffineMap.image_convexHull, hC]
    exact ⟨x.1, ⟨hx, hx'⟩, (hL σ hσ x hx).symm⟩
  · rintro ⟨τ, hτ, hy⟩
    obtain ⟨⟨⟨σ, hσ⟩, ρ⟩, hp, rfl⟩ := Finset.mem_image.1 hτ
    have hρ := (Finset.mem_product.1 hp).2
    rw [Finset.coe_image, ← AffineMap.image_convexHull, hC] at hy
    obtain ⟨z, ⟨hz1, hz2⟩, rfl⟩ := hy
    have hzP : z ∈ P := by
      rw [hTP]
      simp only [mem_iUnion]
      exact ⟨ρ, hρ, hz2⟩
    exact ⟨⟨z, hzP⟩, hL σ hσ ⟨z, hzP⟩ hz1⟩

end PLMaps

/-! ### PL isomorphisms -/

section PLEquivs

variable {X Y Z : Type*} {a b c : ℕ} {e : X → Euc a} {e' : Y → Euc b} {e'' : Z → Euc c}

/-- The inverse of a PL isomorphism. -/
def plSymm (E : PLEquiv e e') : PLEquiv e' e where
  toEquiv := E.toEquiv.symm
  pl := E.pl_symm
  pl_symm := by simpa only [Equiv.symm_symm] using E.pl

/-- Composition of PL isomorphisms. -/
def plTrans (E : PLEquiv e e') (F : PLEquiv e' e'') : PLEquiv e e'' where
  toEquiv := E.toEquiv.trans F.toEquiv
  pl := IsPLMap.comp (h := E.toEquiv) (g := fun y => e'' (F.toEquiv y)) E.pl F.pl
  pl_symm := IsPLMap.comp (h := F.toEquiv.symm) (g := fun y => e (E.toEquiv.symm y))
    F.pl_symm E.pl_symm

end PLEquivs

end ImplicitAtlas.Full.EQ.MFWellPosed.Product.PL

end

