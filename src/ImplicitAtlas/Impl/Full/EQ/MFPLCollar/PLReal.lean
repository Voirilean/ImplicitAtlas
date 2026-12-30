import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.PLBasic

/-!
# Real-valued PL functions and collar layers

Algebra of real-valued PL functions (`add`, `sub`, `max`, `min`) and the proof that vertical
collar layers `{ins t x | x ∈ B, H x ≤ t ≤ H x + h x}` are compact polyhedra.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

/-- A real-valued function `f : Euc a → ℝ` is PL on `S ⊆ Euc a`. -/
def IsPLReal {a : ℕ} (S : Set (Euc a)) (f : Euc a → ℝ) : Prop :=
  IsPLMap (Subtype.val : S → Euc a) (fun x => fun _ : Fin 1 => f x.1)

lemma isPLReal_iff {a : ℕ} {S : Set (Euc a)} {f : Euc a → ℝ} :
    IsPLReal S f ↔
      ∃ T : Finset (Finset (Euc a)),
        S ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc a)) ∧
        ∀ σ ∈ T, ∃ L : Euc a →ᵃ[ℝ] ℝ, ∀ x ∈ S, x ∈ convexHull ℝ (σ : Set (Euc a)) → f x = L x := by
  constructor
  · rintro ⟨T, hcov, haff⟩
    refine ⟨T, fun x hx => hcov ⟨⟨x, hx⟩, rfl⟩, fun σ hσ => ?_⟩
    obtain ⟨L, hL⟩ := haff σ hσ
    let ev0 : Euc 1 →ᵃ[ℝ] ℝ := LinearMap.toAffineMap (LinearMap.proj (0 : Fin 1))
    refine ⟨ev0.comp L, fun x hxS hxσ => ?_⟩
    have := congrFun (hL ⟨x, hxS⟩ hxσ) 0
    simpa [ev0] using this
  · rintro ⟨T, hcov, haff⟩
    refine ⟨T, fun _ ⟨x, hx⟩ => hx ▸ hcov x.2, fun σ hσ => ?_⟩
    obtain ⟨L, hL⟩ := haff σ hσ
    let to1 : ℝ →ᵃ[ℝ] Euc 1 :=
      LinearMap.toAffineMap
        { toFun := fun r _ => r
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
    refine ⟨to1.comp L, fun x hx => ?_⟩
    funext _
    exact hL x.1 x.2 hx

lemma isPLReal_restrict {a : ℕ} {S T : Set (Euc a)} (hST : S ⊆ T) {f : Euc a → ℝ}
    (hf : IsPLReal T f) : IsPLReal S f := by
  unfold IsPLReal at hf ⊢
  exact isPLMap_restrict (f := fun x _ => f x) hST hf

lemma isPLReal_affine {a : ℕ} {P : Set (Euc a)} (hP : IsCompactPolyhedron P)
    (L : Euc a →ᵃ[ℝ] ℝ) : IsPLReal P L := by
  rw [isPLReal_iff]
  obtain ⟨T, hT⟩ := hP
  exact ⟨T, hT ▸ Subset.rfl, fun _ _ => ⟨L, fun _ _ _ => rfl⟩⟩

lemma isPLReal_const {a : ℕ} {P : Set (Euc a)} (hP : IsCompactPolyhedron P) (c : ℝ) :
    IsPLReal P (fun _ => c) :=
  isPLReal_affine hP (AffineMap.const ℝ (Euc a) c)

lemma isPLReal_continuousOn {a : ℕ} {S : Set (Euc a)} {f : Euc a → ℝ} (hf : IsPLReal S f) :
    ContinuousOn f S := by
  have hc : Continuous (fun x : S => f x.1) :=
    (continuous_apply (0 : Fin 1)).comp (IsPLMap.continuous_induced hf)
  exact continuousOn_iff_continuous_restrict.2 hc

/-- Combine two real-valued PL functions on a common refinement of their polytope covers. -/
lemma isPLReal_pair {a : ℕ} {S : Set (Euc a)} {f g : Euc a → ℝ}
    (hf : IsPLReal S f) (hg : IsPLReal S g) :
    ∃ T : Finset (Finset (Euc a)),
      S ⊆ ⋃ σ ∈ T, convexHull ℝ (σ : Set (Euc a)) ∧
      ∀ σ ∈ T, ∃ L₁ L₂ : Euc a →ᵃ[ℝ] ℝ,
        ∀ x ∈ S, x ∈ convexHull ℝ (σ : Set (Euc a)) → f x = L₁ x ∧ g x = L₂ x := by
  rw [isPLReal_iff] at hf hg
  obtain ⟨T₁, hcov₁, haff₁⟩ := hf
  obtain ⟨T₂, hcov₂, haff₂⟩ := hg
  choose C hC using fun p : Finset (Euc a) × Finset (Euc a) =>
    exists_polytope_inter_preimage p.1 p.2 (AffineMap.id ℝ (Euc a))
  refine ⟨(T₁ ×ˢ T₂).image C, ?_, ?_⟩
  · intro x hx
    have h1 := hcov₁ hx; simp only [mem_iUnion] at h1
    obtain ⟨σ₁, hσ₁, hx₁⟩ := h1
    have h2 := hcov₂ hx; simp only [mem_iUnion] at h2
    obtain ⟨σ₂, hσ₂, hx₂⟩ := h2
    refine mem_biUnion (Finset.mem_image.2 ⟨(σ₁, σ₂), Finset.mem_product.2 ⟨hσ₁, hσ₂⟩, rfl⟩) ?_
    rw [hC]; exact ⟨hx₁, hx₂⟩
  · intro ρ hρ
    obtain ⟨⟨σ₁, σ₂⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    obtain ⟨hσ₁, hσ₂⟩ := Finset.mem_product.1 hp
    obtain ⟨L₁, hL₁⟩ := haff₁ σ₁ hσ₁
    obtain ⟨L₂, hL₂⟩ := haff₂ σ₂ hσ₂
    refine ⟨L₁, L₂, fun x hxS hxρ => ?_⟩
    rw [hC] at hxρ
    exact ⟨hL₁ x hxS hxρ.1, hL₂ x hxS hxρ.2⟩

lemma isPLReal_add {a : ℕ} {S : Set (Euc a)} {f g : Euc a → ℝ}
    (hf : IsPLReal S f) (hg : IsPLReal S g) : IsPLReal S (fun x => f x + g x) := by
  rw [isPLReal_iff]
  obtain ⟨T, hcov, haff⟩ := isPLReal_pair hf hg
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L₁, L₂, hL⟩ := haff σ hσ
  refine ⟨L₁ + L₂, fun x hxS hxσ => ?_⟩
  have ⟨h1, h2⟩ := hL x hxS hxσ
  simp [h1, h2]

lemma isPLReal_sub {a : ℕ} {S : Set (Euc a)} {f g : Euc a → ℝ}
    (hf : IsPLReal S f) (hg : IsPLReal S g) : IsPLReal S (fun x => f x - g x) := by
  rw [isPLReal_iff]
  obtain ⟨T, hcov, haff⟩ := isPLReal_pair hf hg
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L₁, L₂, hL⟩ := haff σ hσ
  refine ⟨L₁ - L₂, fun x hxS hxσ => ?_⟩
  have ⟨h1, h2⟩ := hL x hxS hxσ
  simp [h1, h2]

lemma isPLReal_neg {a : ℕ} {S : Set (Euc a)} {f : Euc a → ℝ}
    (hf : IsPLReal S f) : IsPLReal S (fun x => -f x) := by
  rw [isPLReal_iff] at hf ⊢
  obtain ⟨T, hcov, haff⟩ := hf
  refine ⟨T, hcov, fun σ hσ => ?_⟩
  obtain ⟨L, hL⟩ := haff σ hσ
  exact ⟨-L, fun x hxS hxσ => by simp [hL x hxS hxσ]⟩

lemma isPLReal_max {a : ℕ} {S : Set (Euc a)} {f g : Euc a → ℝ}
    (hf : IsPLReal S f) (hg : IsPLReal S g) : IsPLReal S (fun x => max (f x) (g x)) := by
  rw [isPLReal_iff]
  obtain ⟨T, hcov, haff⟩ := isPLReal_pair hf hg
  choose L₁ L₂ hL using haff
  choose C₁ hC₁ using fun σ : {σ // σ ∈ T} =>
    exists_polytope_inter_nonpos σ.1 (L₂ σ.1 σ.2 - L₁ σ.1 σ.2)
  choose C₂ hC₂ using fun σ : {σ // σ ∈ T} =>
    exists_polytope_inter_nonpos σ.1 (L₁ σ.1 σ.2 - L₂ σ.1 σ.2)
  refine ⟨T.attach.image C₁ ∪ T.attach.image C₂, ?_, ?_⟩
  · intro x hx
    have h1 := hcov hx; simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hxσ⟩ := h1
    rcases le_total (L₂ σ hσ x) (L₁ σ hσ x) with hle | hle
    · refine mem_biUnion (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩)) ?_
      rw [hC₁]; exact ⟨hxσ, by change L₂ σ hσ x - L₁ σ hσ x ≤ 0; linarith⟩
    · refine mem_biUnion (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨⟨σ, hσ⟩, Finset.mem_attach _ _, rfl⟩)) ?_
      rw [hC₂]; exact ⟨hxσ, by change L₁ σ hσ x - L₂ σ hσ x ≤ 0; linarith⟩
  · intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h
    · obtain ⟨⟨σ, hσ⟩, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨L₁ σ hσ, fun x hxS hxρ => ?_⟩
      rw [hC₁] at hxρ
      have ⟨h1, h2⟩ := hL σ hσ x hxS hxρ.1
      have hle : L₂ σ hσ x - L₁ σ hσ x ≤ 0 := hxρ.2
      rw [h1, h2, max_eq_left (by linarith)]
    · obtain ⟨⟨σ, hσ⟩, _, rfl⟩ := Finset.mem_image.1 h
      refine ⟨L₂ σ hσ, fun x hxS hxρ => ?_⟩
      rw [hC₂] at hxρ
      have ⟨h1, h2⟩ := hL σ hσ x hxS hxρ.1
      have hle : L₁ σ hσ x - L₂ σ hσ x ≤ 0 := hxρ.2
      rw [h1, h2, max_eq_right (by linarith)]

lemma isPLReal_min {a : ℕ} {S : Set (Euc a)} {f g : Euc a → ℝ}
    (hf : IsPLReal S f) (hg : IsPLReal S g) : IsPLReal S (fun x => min (f x) (g x)) := by
  have h := isPLReal_neg (isPLReal_max (isPLReal_neg hf) (isPLReal_neg hg))
  convert h using 1
  funext x
  rcases le_total (f x) (g x) with hle | hle
  · rw [min_eq_left hle, max_eq_left (neg_le_neg hle), neg_neg]
  · rw [min_eq_right hle, max_eq_right (neg_le_neg hle), neg_neg]

/-! ### Collar layers as compact polyhedra -/

/-- A vertical collar layer `{ins t x | x ∈ B, H x ≤ t ≤ H x + h x}`. -/
def collarLayer {N : ℕ} (B : Set (Euc N)) (H h : Euc N → ℝ) : Set (Euc (N + 1)) :=
  {v | ∃ x ∈ B, ∃ t ∈ Icc (H x) (H x + h x), v = ins t x}

/-- The partial collar `W(H) = (ins 0 '' P) ∪ {ins t x | x ∈ B, 0 ≤ t ≤ H x}`. -/
def partialCollar {N : ℕ} (P B : Set (Euc N)) (H : Euc N → ℝ) : Set (Euc (N + 1)) :=
  (ins 0 '' P) ∪ collarLayer B (fun _ => 0) H

lemma isCompactPolyhedron_collarLayer {N : ℕ} {B : Set (Euc N)}
    (hB : IsCompactPolyhedron B) {H h : Euc N → ℝ}
    (hH : IsPLReal B H) (hh : IsPLReal B h) (hhnn : ∀ x ∈ B, 0 ≤ h x) :
    IsCompactPolyhedron (collarLayer B H h) := by
  obtain ⟨TB, hTB⟩ := hB
  obtain ⟨Tp, hcovp, haffp⟩ := isPLReal_pair hH hh
  choose L₁ L₂ hL using haffp
  choose C hC using fun p : Finset (Euc N) × {τ // τ ∈ Tp} =>
    exists_polytope_inter_preimage p.1 p.2.1 (AffineMap.id ℝ (Euc N))
  let pieces : Finset (Finset (Euc N) × {τ // τ ∈ Tp}) := TB ×ˢ Tp.attach
  let liftVerts : Finset (Euc N) × {τ // τ ∈ Tp} → Finset (Euc (N + 1)) := fun p =>
    (C p).image (insAff (L₁ p.2.1 p.2.2)) ∪ (C p).image (insAff (L₁ p.2.1 p.2.2 + L₂ p.2.1 p.2.2))
  refine ⟨pieces.image liftVerts, ?_⟩
  ext v
  simp only [collarLayer, mem_setOf_eq, mem_iUnion, Finset.mem_image]
  constructor
  · rintro ⟨x, hxB, t, ⟨ht1, ht2⟩, rfl⟩
    have h1 : x ∈ ⋃ σ ∈ TB, convexHull ℝ (σ : Set (Euc N)) := hTB ▸ hxB
    simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hxσ⟩ := h1
    have h2 := hcovp hxB; simp only [mem_iUnion] at h2
    obtain ⟨τ, hτ, hxτ⟩ := h2
    let p : Finset (Euc N) × {τ // τ ∈ Tp} := (σ, ⟨τ, hτ⟩)
    have hp : p ∈ pieces := Finset.mem_product.2 ⟨hσ, Finset.mem_attach _ _⟩
    refine ⟨liftVerts p, ⟨p, hp, rfl⟩, ?_⟩
    have hxC : x ∈ convexHull ℝ (C p : Set (Euc N)) := by
      rw [hC]; exact ⟨hxσ, hxτ⟩
    have ⟨hHx, hhx⟩ := hL τ hτ x hxB hxτ
    have hv_lo : ins (L₁ τ hτ x) x ∈ convexHull ℝ (liftVerts p : Set (Euc (N + 1))) := by
      refine convexHull_mono (Finset.coe_subset.2 Finset.subset_union_left) ?_
      rw [Finset.coe_image, ← AffineMap.image_convexHull]
      exact ⟨x, hxC, rfl⟩
    have hv_hi : ins ((L₁ τ hτ + L₂ τ hτ) x) x ∈ convexHull ℝ (liftVerts p : Set (Euc (N + 1))) := by
      refine convexHull_mono (Finset.coe_subset.2 Finset.subset_union_right) ?_
      rw [Finset.coe_image, ← AffineMap.image_convexHull]
      exact ⟨x, hxC, rfl⟩
    rcases eq_or_lt_of_le (hhnn x hxB) with hh0 | hhpos
    · have ht_eq : t = L₁ τ hτ x := by linarith
      rw [ht_eq]; exact hv_lo
    · let lam : ℝ := (t - H x) / h x
      have hlam0 : 0 ≤ lam := div_nonneg (by linarith) hhpos.le
      have hlam1 : lam ≤ 1 := (div_le_one hhpos).2 (by linarith)
      have hcomb : ins t x = (1 - lam) • ins (L₁ τ hτ x) x + lam • ins ((L₁ τ hτ + L₂ τ hτ) x) x := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i
        · change t = (1 - lam) * (L₁ τ hτ x) + lam * ((L₁ τ hτ x) + (L₂ τ hτ x))
          rw [← hHx, ← hhx]
          dsimp only [lam]
          field_simp [hhpos.ne']; ring
        · simp only [ins, Fin.cons_succ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
      rw [hcomb]
      exact (convex_convexHull ℝ _) hv_lo hv_hi (by linarith) hlam0 (by ring)
  · rintro ⟨ρ, ⟨p, hp, rfl⟩, hvρ⟩
    obtain ⟨hσ, -⟩ := Finset.mem_product.1 hp
    obtain ⟨w, hw0, hw1, hww⟩ := (mem_convexHull_iff_weights (liftVerts p) v).1 hvρ
    have hv_prop : ∀ u ∈ liftVerts p,
        Fin.tail u ∈ convexHull ℝ (C p : Set (Euc N)) ∧
        L₁ p.2.1 p.2.2 (Fin.tail u) ≤ u 0 ∧
        u 0 ≤ L₁ p.2.1 p.2.2 (Fin.tail u) + L₂ p.2.1 p.2.2 (Fin.tail u) := by
      intro u hu
      rcases Finset.mem_union.1 hu with h1 | h2
      · obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.1 h1
        have hyHull : y ∈ convexHull ℝ (C p : Set (Euc N)) := subset_convexHull ℝ _ hyC
        have hyB : y ∈ B := by
          rw [hC] at hyHull; exact hTB ▸ mem_biUnion hσ hyHull.1
        have hyτ : y ∈ convexHull ℝ (p.2.1 : Set (Euc N)) := by
          rw [hC] at hyHull; exact hyHull.2
        have ⟨_, hhy⟩ := hL p.2.1 p.2.2 y hyB hyτ
        refine ⟨by simpa [insAff, tail_ins] using hyHull, ?_, ?_⟩
        · simp [insAff, ins, tail_ins]
        · simp only [insAff, AffineMap.coe_mk, ins_zero_apply, tail_ins]
          linarith [hhnn y hyB]
      · obtain ⟨y, hyC, rfl⟩ := Finset.mem_image.1 h2
        have hyHull : y ∈ convexHull ℝ (C p : Set (Euc N)) := subset_convexHull ℝ _ hyC
        have hyB : y ∈ B := by
          rw [hC] at hyHull; exact hTB ▸ mem_biUnion hσ hyHull.1
        have hyτ : y ∈ convexHull ℝ (p.2.1 : Set (Euc N)) := by
          rw [hC] at hyHull; exact hyHull.2
        have ⟨_, hhy⟩ := hL p.2.1 p.2.2 y hyB hyτ
        refine ⟨by simpa [insAff, tail_ins] using hyHull, ?_, ?_⟩
        · simp only [insAff, AffineMap.coe_mk, ins_zero_apply, tail_ins]
          change L₁ p.2.1 p.2.2 y ≤ L₁ p.2.1 p.2.2 y + L₂ p.2.1 p.2.2 y
          linarith [hhnn y hyB]
        · simp only [insAff, AffineMap.coe_mk, ins_zero_apply, tail_ins]
          exact le_rfl
    let x : Euc N := Fin.tail v
    have hxsum : x = ∑ u ∈ liftVerts p, w u • Fin.tail u := by
      change Fin.tail v = _
      rw [← hww]
      funext i; simp [Fin.tail]
    have hxC : x ∈ convexHull ℝ (C p : Set (Euc N)) := by
      rw [hxsum]
      exact (convex_convexHull ℝ _).sum_mem (fun u hu => hw0 u hu) hw1 (fun u hu => (hv_prop u hu).1)
    have hxB : x ∈ B := by
      rw [hC] at hxC; exact hTB ▸ mem_biUnion hσ hxC.1
    have hxτ : x ∈ convexHull ℝ (p.2.1 : Set (Euc N)) := by
      rw [hC] at hxC; exact hxC.2
    have ⟨hHx, hhx⟩ := hL p.2.1 p.2.2 x hxB hxτ
    have hL1sum : L₁ p.2.1 p.2.2 x = ∑ u ∈ liftVerts p, w u * L₁ p.2.1 p.2.2 (Fin.tail u) := by
      rw [hxsum]; exact affineMap_sum_smul (L₁ p.2.1 p.2.2) (liftVerts p) w Fin.tail hw1
    have hL2sum : L₂ p.2.1 p.2.2 x = ∑ u ∈ liftVerts p, w u * L₂ p.2.1 p.2.2 (Fin.tail u) := by
      rw [hxsum]; exact affineMap_sum_smul (L₂ p.2.1 p.2.2) (liftVerts p) w Fin.tail hw1
    have hv0sum : v 0 = ∑ u ∈ liftVerts p, w u * u 0 := by
      rw [← hww]; simp [Finset.sum_apply]
    refine ⟨x, hxB, v 0, ⟨?_, ?_⟩, (ins_head_tail v).symm⟩
    · rw [hHx, hL1sum, hv0sum]
      exact Finset.sum_le_sum fun u hu => mul_le_mul_of_nonneg_left (hv_prop u hu).2.1 (hw0 u hu)
    · rw [hHx, hhx, hL1sum, hL2sum, hv0sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun u hu => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (hv_prop u hu).2.2 (hw0 u hu)

lemma isCompactPolyhedron_partialCollar {N : ℕ} {P B : Set (Euc N)}
    (hP : IsCompactPolyhedron P) (hB : IsCompactPolyhedron B) {H : Euc N → ℝ}
    (hH : IsPLReal B H) (hHnn : ∀ x ∈ B, 0 ≤ H x) :
    IsCompactPolyhedron (partialCollar P B H) :=
  isCompactPolyhedron_union (isCompactPolyhedron_affine_image hP (ins0Aff N))
    (isCompactPolyhedron_collarLayer hB (isPLReal_const hB 0) hH hHnn)

end ImplicitAtlas.Full.EQ.MFPLCollar

end
