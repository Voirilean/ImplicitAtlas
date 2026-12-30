import ImplicitAtlas.Impl.Full.EQ.MFPLCollar.PLReal

/-!
# Explicit global PL corner-flattening map

Constructs an explicit global PL homeomorphism `flattenMap` / `unflattenMap` on `Euc k` that
flattens a nonnegative orthant `{z | ∀ i ∈ I, 0 ≤ z i}` into the half-space `{w | 0 ≤ w i₀}`.
-/

noncomputable section

open Set Metric Topology Classical
open ImplicitAtlas.Full.EQ
open ImplicitAtlas.Full.EQ.MFChainOps

namespace ImplicitAtlas.Full.EQ.MFPLCollar

/-! ### Polytope intersection with finitely many half-spaces -/

lemma exists_polytope_inter_finset_nonpos {a : ℕ} {ι : Type*} (s : Finset ι)
    (A : Finset (Euc a)) (L : ι → Euc a →ᵃ[ℝ] ℝ) :
    ∃ C : Finset (Euc a), convexHull ℝ (C : Set (Euc a)) =
      {x | x ∈ convexHull ℝ (A : Set (Euc a)) ∧ ∀ i ∈ s, L i x ≤ 0} := by
  induction s using Finset.induction with
  | empty =>
    refine ⟨A, ?_⟩
    ext x; simp
  | @insert i s hi ih =>
    obtain ⟨C₁, hC₁⟩ := ih
    obtain ⟨C₂, hC₂⟩ := exists_polytope_inter_nonpos C₁ (L i)
    refine ⟨C₂, ?_⟩
    rw [hC₂, hC₁]
    ext x
    simp only [mem_setOf_eq, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hxA, hxs⟩, hxi⟩
      refine ⟨hxA, fun j hj => ?_⟩
      rcases hj with rfl | hjs
      · exact hxi
      · exact hxs j hjs
    · rintro ⟨hxA, hall⟩
      exact ⟨⟨hxA, fun j hj => hall j (Or.inr hj)⟩, hall i (Or.inl rfl)⟩

/-! ### Explicit global PL corner-flattening map -/

def flattenMap {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (z : Euc k) : Euc k :=
  fun j =>
    if j = i₀ then (I.image fun r => z r).min' ⟨z i₀, Finset.mem_image_of_mem _ hi₀⟩
    else if j ∈ I then z j - z i₀
    else z j

def unflattenAux {k : ℕ} (i₀ : Fin k) (w : Euc k) (j : Fin k) : ℝ :=
  if j = i₀ then 0 else w j

def unflattenMap {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (w : Euc k) : Euc k :=
  fun j =>
    if j ∈ I then
      w i₀ + unflattenAux i₀ w j -
        (I.image (unflattenAux i₀ w)).min' ⟨0, by
          refine Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩
    else w j

lemma unflatten_flatten {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (z : Euc k) :
    unflattenMap I i₀ hi₀ (flattenMap I i₀ hi₀ z) = z := by
  have haux : ∀ r ∈ I, unflattenAux i₀ (flattenMap I i₀ hi₀ z) r = z r - z i₀ := by
    intro r hr
    by_cases hri : r = i₀
    · subst hri; simp [unflattenAux]
    · simp [unflattenAux, flattenMap, hri, hr]
  set m1 : ℝ := (I.image fun r => z r).min' ⟨z i₀, Finset.mem_image_of_mem _ hi₀⟩
  set m2 : ℝ := (I.image (unflattenAux i₀ (flattenMap I i₀ hi₀ z))).min'
    ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩
  have hm2 : m2 = m1 - z i₀ := by
    apply le_antisymm
    · obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 (Finset.min'_mem (I.image fun r => z r)
        ⟨z i₀, Finset.mem_image_of_mem _ hi₀⟩)
      have hle : m2 ≤ unflattenAux i₀ (flattenMap I i₀ hi₀ z) r :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
      rw [haux r hr, hrm] at hle
      exact hle
    · refine Finset.le_min' _ _ _ ?_
      rintro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
      rw [haux r hr]
      have hle : m1 ≤ z r := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
      linarith
  funext j
  unfold unflattenMap
  by_cases hj : j ∈ I
  · rw [if_pos hj, haux j hj]
    change flattenMap I i₀ hi₀ z i₀ + (z j - z i₀) - m2 = z j
    have hfi₀ : flattenMap I i₀ hi₀ z i₀ = m1 := by simp [flattenMap, m1]
    rw [hfi₀, hm2]; ring
  · rw [if_neg hj]
    have hji : j ≠ i₀ := fun h => hj (h ▸ hi₀)
    simp [flattenMap, hj, hji]

lemma flatten_unflatten {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (w : Euc k) :
    flattenMap I i₀ hi₀ (unflattenMap I i₀ hi₀ w) = w := by
  set m : ℝ := (I.image (unflattenAux i₀ w)).min'
    ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩
  have hu : ∀ r ∈ I, unflattenMap I i₀ hi₀ w r = w i₀ + unflattenAux i₀ w r - m := by
    intro r hr; simp [unflattenMap, hr, m]
  have hui₀ : unflattenMap I i₀ hi₀ w i₀ = w i₀ - m := by
    rw [hu i₀ hi₀]; simp [unflattenAux]
  funext j
  unfold flattenMap
  by_cases hji : j = i₀
  · rw [if_pos hji, hji]
    apply le_antisymm
    · obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 (Finset.min'_mem (I.image (unflattenAux i₀ w))
        ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩)
      have hle := Finset.min'_le (I.image fun r => unflattenMap I i₀ hi₀ w r)
        (unflattenMap I i₀ hi₀ w r) (Finset.mem_image_of_mem _ hr)
      have hle' := hle.trans_eq (hu r hr)
      rw [hrm] at hle'
      linarith
    · refine Finset.le_min' _ _ _ ?_
      rintro y hy
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hy
      rw [hu r hr]
      have hle : m ≤ unflattenAux i₀ w r := Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
      linarith
  · rw [if_neg hji]
    by_cases hj : j ∈ I
    · rw [if_pos hj, hu j hj, hui₀]
      simp [unflattenAux, hji]
    · rw [if_neg hj]
      simp [unflattenMap, hj]

lemma flatten_zero {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) :
    flattenMap I i₀ hi₀ 0 = 0 := by
  funext j
  unfold flattenMap
  by_cases hji : j = i₀
  · rw [if_pos hji]
    apply le_antisymm
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi₀)
    · refine Finset.le_min' _ _ _ ?_
      rintro y hy; obtain ⟨r, _, rfl⟩ := Finset.mem_image.1 hy; exact le_rfl
  · by_cases hj : j ∈ I <;> simp [hji, hj]

lemma unflatten_zero {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) :
    unflattenMap I i₀ hi₀ 0 = 0 := by
  calc unflattenMap I i₀ hi₀ 0
      = unflattenMap I i₀ hi₀ (flattenMap I i₀ hi₀ 0) := by rw [flatten_zero]
    _ = 0 := unflatten_flatten I i₀ hi₀ 0

lemma norm_unflatten_le {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (w : Euc k) :
    ‖unflattenMap I i₀ hi₀ w‖ ≤ 3 * ‖w‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  unfold unflattenMap
  by_cases hj : j ∈ I
  · rw [if_pos hj, Real.norm_eq_abs]
    have h1 : |w i₀| ≤ ‖w‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm w i₀
    have h2 : |unflattenAux i₀ w j| ≤ ‖w‖ := by
      unfold unflattenAux
      split_ifs
      · simp [norm_nonneg]
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm w j
    set m : ℝ := (I.image (unflattenAux i₀ w)).min'
      ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩ with hmdef
    obtain ⟨r, _, hrm⟩ := Finset.mem_image.1 (Finset.min'_mem (I.image (unflattenAux i₀ w))
      ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩)
    have h3 : |m| ≤ ‖w‖ := by
      rw [hmdef, ← hrm]
      unfold unflattenAux
      split_ifs
      · simp [norm_nonneg]
      · simpa [Real.norm_eq_abs] using norm_le_pi_norm w r
    rw [abs_le] at h1 h2 h3 ⊢
    constructor <;> linarith
  · rw [if_neg hj]
    have h1 : ‖w j‖ ≤ ‖w‖ := norm_le_pi_norm w j
    linarith [norm_nonneg w]

lemma flatten_nonneg_iff {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (z : Euc k) :
    (∀ i ∈ I, 0 ≤ z i) ↔ 0 ≤ flattenMap I i₀ hi₀ z i₀ := by
  unfold flattenMap
  rw [if_pos rfl]
  simp only [Finset.le_min'_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

lemma flatten_pos_iff {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I) (z : Euc k) :
    (∀ i ∈ I, 0 < z i) ↔ 0 < flattenMap I i₀ hi₀ z i₀ := by
  unfold flattenMap
  rw [if_pos rfl]
  simp only [Finset.lt_min'_iff, Finset.mem_image, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]

lemma isPLMap_flatten {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I)
    {P : Set (Euc k)} (hP : IsCompactPolyhedron P) :
    IsPLMap (Subtype.val : P → Euc k) (fun z => flattenMap I i₀ hi₀ z.1) := by
  obtain ⟨TP, hTP⟩ := hP
  let projL : Fin k → Euc k →ₗ[ℝ] ℝ := fun j => LinearMap.proj j
  let diffL : Fin k → Fin k → Euc k →ᵃ[ℝ] ℝ := fun r s =>
    LinearMap.toAffineMap (projL r - projL s)
  choose C hC using fun p : Finset (Euc k) × Fin k =>
    exists_polytope_inter_finset_nonpos I p.1 (diffL p.2)
  refine ⟨(TP ×ˢ I).image C, ?_, ?_⟩
  · rintro _ ⟨⟨z, hzP⟩, rfl⟩
    have h1 : z ∈ ⋃ σ ∈ TP, convexHull ℝ (σ : Set (Euc k)) := hTP ▸ hzP
    simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hzσ⟩ := h1
    obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 (Finset.min'_mem (I.image fun r => z r)
      ⟨z i₀, Finset.mem_image_of_mem _ hi₀⟩)
    refine mem_biUnion (Finset.mem_image.2 ⟨(σ, r), Finset.mem_product.2 ⟨hσ, hr⟩, rfl⟩) ?_
    rw [hC]
    refine ⟨hzσ, fun s hs => ?_⟩
    have hle : z r ≤ z s := hrm.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
    change z r - z s ≤ 0; linarith
  · intro ρ hρ
    obtain ⟨⟨σ, r⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    have hr : r ∈ I := (Finset.mem_product.1 hp).2
    let Lr : Euc k →ᵃ[ℝ] Euc k :=
      LinearMap.toAffineMap
        { toFun := fun z j => if j = i₀ then z r else if j ∈ I then z j - z i₀ else z j
          map_add' := fun x y => by
            funext j; simp only [Pi.add_apply, map_add]; split_ifs <;> ring
          map_smul' := fun c x => by
            funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; split_ifs <;> ring }
    refine ⟨Lr, fun z hz => ?_⟩
    rw [hC] at hz
    funext j
    unfold flattenMap
    change (if j = i₀ then _ else if j ∈ I then z.1 j - z.1 i₀ else z.1 j) =
      (if j = i₀ then z.1 r else if j ∈ I then z.1 j - z.1 i₀ else z.1 j)
    split_ifs with hji
    · apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
      · refine Finset.le_min' _ _ _ ?_
        rintro y hy; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        have hle : z.1 r - z.1 s ≤ 0 := hz.2 s hs
        linarith
    · rfl
    · rfl

lemma isPLMap_unflatten {k : ℕ} (I : Finset (Fin k)) (i₀ : Fin k) (hi₀ : i₀ ∈ I)
    {P : Set (Euc k)} (hP : IsCompactPolyhedron P) :
    IsPLMap (Subtype.val : P → Euc k) (fun w => unflattenMap I i₀ hi₀ w.1) := by
  obtain ⟨TP, hTP⟩ := hP
  let auxL : Fin k → Euc k →ₗ[ℝ] ℝ := fun j =>
    if j = i₀ then 0 else LinearMap.proj j
  have hauxL : ∀ j w, auxL j w = unflattenAux i₀ w j := fun j w => by
    unfold auxL unflattenAux; split_ifs <;> simp
  let diffL : Fin k → Fin k → Euc k →ᵃ[ℝ] ℝ := fun r s =>
    LinearMap.toAffineMap (auxL r - auxL s)
  choose C hC using fun p : Finset (Euc k) × Fin k =>
    exists_polytope_inter_finset_nonpos I p.1 (diffL p.2)
  refine ⟨(TP ×ˢ I).image C, ?_, ?_⟩
  · rintro _ ⟨⟨w, hwP⟩, rfl⟩
    have h1 : w ∈ ⋃ σ ∈ TP, convexHull ℝ (σ : Set (Euc k)) := hTP ▸ hwP
    simp only [mem_iUnion] at h1
    obtain ⟨σ, hσ, hwσ⟩ := h1
    obtain ⟨r, hr, hrm⟩ := Finset.mem_image.1 (Finset.min'_mem (I.image (unflattenAux i₀ w))
      ⟨0, Finset.mem_image.2 ⟨i₀, hi₀, by simp [unflattenAux]⟩⟩)
    refine mem_biUnion (Finset.mem_image.2 ⟨(σ, r), Finset.mem_product.2 ⟨hσ, hr⟩, rfl⟩) ?_
    rw [hC]
    refine ⟨hwσ, fun s hs => ?_⟩
    have hle : unflattenAux i₀ w r ≤ unflattenAux i₀ w s :=
      hrm.symm ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem _ hs)
    change auxL r w - auxL s w ≤ 0
    rw [hauxL, hauxL]; linarith
  · intro ρ hρ
    obtain ⟨⟨σ, r⟩, hp, rfl⟩ := Finset.mem_image.1 hρ
    have hr : r ∈ I := (Finset.mem_product.1 hp).2
    let Lr : Euc k →ᵃ[ℝ] Euc k :=
      LinearMap.toAffineMap
        { toFun := fun w j => if j ∈ I then w i₀ + auxL j w - auxL r w else w j
          map_add' := fun x y => by
            funext j; simp only [Pi.add_apply, map_add]; split_ifs <;> ring
          map_smul' := fun c x => by
            funext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, map_smul]; split_ifs <;> ring }
    refine ⟨Lr, fun w hw => ?_⟩
    rw [hC] at hw
    funext j
    unfold unflattenMap
    change (if j ∈ I then w.1 i₀ + unflattenAux i₀ w.1 j - _ else w.1 j) =
      (if j ∈ I then w.1 i₀ + auxL j w.1 - auxL r w.1 else w.1 j)
    split_ifs with hj
    · rw [hauxL j w.1, hauxL r w.1]
      congr 1
      apply le_antisymm
      · exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hr)
      · refine Finset.le_min' _ _ _ ?_
        rintro y hy; obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hy
        have hle : auxL r w.1 - auxL s w.1 ≤ 0 := hw.2 s hs
        rw [hauxL, hauxL] at hle; linarith
    · rfl

end ImplicitAtlas.Full.EQ.MFPLCollar

end
