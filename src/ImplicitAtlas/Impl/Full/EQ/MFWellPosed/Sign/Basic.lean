import Mathlib
import ImplicitAtlas.Specs.Full.EQ.ManifoldFaces

/-!
# Constancy of the cone determinant of an injective piecewise linear map

Let `f : U → ℝ^{n+1}` be piecewise linear on a connected open `U ⊆ ℝⁿ`, avoiding `p`, with
injective cone `(t, y) ↦ t (f y - p)`.  On every affine piece the determinant of
`[L x - p | DL]` is nonzero and its sign does not depend on the piece.
-/

noncomputable section

open Set Metric Topology ImplicitAtlas.Full.EQ

namespace ImplicitAtlas.Full.EQ.MFWellPosed.Sign

variable {n : ℕ}

/-- The linear map `h ↦ h₀ v + A (h₁, …, hₙ)`. -/
def coneMap (v : Euc (n + 1)) (A : Euc n →ₗ[ℝ] Euc (n + 1)) : Euc (n + 1) →ₗ[ℝ] Euc (n + 1) :=
  (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight v +
    A.comp (LinearMap.funLeft ℝ ℝ Fin.succ)

theorem coneMap_apply (v : Euc (n + 1)) (A : Euc n →ₗ[ℝ] Euc (n + 1)) (h : Euc (n + 1)) :
    coneMap v A h = h 0 • v + A (fun i => h i.succ) := rfl

theorem det_id_add_smulRight {m : ℕ} (ψ : (Fin m → ℝ) →ₗ[ℝ] ℝ) (u : Fin m → ℝ) :
    LinearMap.det (LinearMap.id + ψ.smulRight u) = 1 + ψ u := by
  classical
  have hM : LinearMap.toMatrix' (LinearMap.id + ψ.smulRight u) =
      1 + Matrix.col Unit u * Matrix.row Unit (fun j => ψ (Pi.single j 1)) := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    have e : (fun j' => if j' = j then (1 : ℝ) else 0) = Pi.single j 1 := by
      funext k
      rw [Pi.single_apply]
    rw [e]
    simp [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, mul_comm]
  rw [← LinearMap.det_toMatrix', hM, Matrix.det_one_add_col_mul_row]
  congr 1
  rw [dotProduct]
  conv_rhs => rw [pi_eq_sum_univ u]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]
  congr 2
  funext k
  rw [Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The determinant of an affine piece at a point. -/
def D (p : Euc (n + 1)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (x : Euc n) : ℝ :=
  LinearMap.det (coneMap (L x - p) L.linear)

theorem D_eq (p : Euc (n + 1)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (x y : Euc n) :
    D p L x = D p L y := by
  set u : Euc (n + 1) := Fin.cons 0 (x - y)
  have h : coneMap (L x - p) L.linear = coneMap (L y - p) L.linear ∘ₗ
      (LinearMap.id + (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight u) := by
    refine LinearMap.ext fun h => ?_
    have e0 : (h + h 0 • u) 0 = h 0 := by
      simp [u]
    have e1 : (fun i : Fin n => (h + h 0 • u) i.succ) =
        (fun i => h i.succ) + h 0 • (x - y) := by
      funext i
      simp [u]
    have e2 : L.linear (x - y) = L x - L y := by
      have := L.linearMap_vsub x y
      simpa only [vsub_eq_sub] using this
    change h 0 • (L x - p) + L.linear (fun i => h i.succ) =
      (h + h 0 • u) 0 • (L y - p) + L.linear (fun i => (h + h 0 • u) i.succ)
    rw [e0, e1, map_add, map_smul, e2]
    module
  unfold D
  rw [h, LinearMap.det_comp, det_id_add_smulRight]
  have : (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0) u = 0 := by
    simp [u]
  rw [this, add_zero, mul_one]

theorem affine_eq_of_eqOn_open {m : ℕ} {L L' : Euc n →ᵃ[ℝ] Euc m} {O : Set (Euc n)}
    (hO : IsOpen O) (hne : O.Nonempty) (h : EqOn L L' O) : L = L' := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO y hy
  refine AffineMap.ext fun z => ?_
  set ε : ℝ := r / (‖z - y‖ + 1) / 2
  have hε : 0 < ε := by positivity
  have hz : AffineMap.lineMap y z ε ∈ O := by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm, AffineMap.lineMap_apply_module']
    rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hε.le]
    have h1 : ‖z - y‖ < ‖z - y‖ + 1 := by linarith
    have h2 : r / (‖z - y‖ + 1) * ‖z - y‖ ≤ r := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left h1.le hr.le
    have h3 : ε * ‖z - y‖ = r / (‖z - y‖ + 1) * ‖z - y‖ / 2 := by
      simp only [ε]
      ring
    rw [h3]
    linarith
  have e := h hz
  rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, h hy] at e
  rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module'] at e
  have e' := add_right_cancel e
  have := smul_right_injective (Euc m) hε.ne' e'
  exact sub_left_inj.1 this

/-- A point of a nonempty open set avoiding finitely many closed sets with empty interior
relative to it. -/
theorem exists_avoid {α X : Type*} [TopologicalSpace X] (s : Finset α) (F : α → Set X)
    (O : Set X) (hF : ∀ a ∈ s, IsClosed (F a) ∧ interior (F a ∩ O) = ∅) (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, ∀ a ∈ s, x ∉ F a := by
  classical
  induction s using Finset.induction_on generalizing O with
  | empty => exact ⟨hne.some, hne.some_mem, fun a ha => absurd ha (Finset.not_mem_empty a)⟩
  | @insert a s ha ih =>
    have h1 : (O \ F a).Nonempty := by
      rw [nonempty_iff_ne_empty]
      intro h
      have hsub : O ⊆ interior (F a ∩ O) :=
        interior_maximal (subset_inter (diff_eq_empty.1 h) Subset.rfl) hO
      rw [(hF a (Finset.mem_insert_self _ _)).2] at hsub
      exact hne.ne_empty (subset_empty_iff.1 hsub)
    obtain ⟨x, hx, h⟩ := ih (O \ F a) (fun b hb => ⟨(hF b (Finset.mem_insert_of_mem hb)).1,
        subset_empty_iff.1 ((interior_mono (inter_subset_inter_right _ diff_subset)).trans
          (hF b (Finset.mem_insert_of_mem hb)).2.subset)⟩)
      (hO.sdiff (hF a (Finset.mem_insert_self _ _)).1) h1
    refine ⟨x, hx.1, fun b hb => ?_⟩
    rcases Finset.mem_insert.1 hb with rfl | hb
    · exact hx.2
    · exact h b hb

theorem interior_affine_empty (A : AffineSubspace ℝ (Euc n))
    (hA : Module.finrank ℝ A.direction < n) : interior (A : Set (Euc n)) = ∅ := by
  by_contra h
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 h
  have htop : affineSpan ℝ (interior (A : Set (Euc n))) = ⊤ :=
    isOpen_interior.affineSpan_eq_top ⟨y, hy⟩
  have hle : affineSpan ℝ (interior (A : Set (Euc n))) ≤ A :=
    affineSpan_le.2 interior_subset
  rw [htop, top_le_iff] at hle
  rw [hle, AffineSubspace.direction_top, finrank_top] at hA
  simp at hA

theorem isClosed_affine (A : AffineSubspace ℝ (Euc n)) : IsClosed (A : Set (Euc n)) :=
  A.closed_of_finiteDimensional

/-- A ball minus an affine subspace of codimension at least two is preconnected. -/
theorem ball_diff_preconnected (A : AffineSubspace ℝ (Euc n))
    (hA : Module.finrank ℝ A.direction + 2 ≤ n) (x : Euc n) (r : ℝ) (hr : 0 < r) :
    IsPreconnected (ball x r \ (A : Set (Euc n))) := by
  rcases (A : Set (Euc n)).eq_empty_or_nonempty with hE | ⟨z0, hz0⟩
  · rw [hE, diff_empty]
    exact (convex_ball x r).isPreconnected
  refine isPreconnected_of_forall_pair fun a ha b hb => ?_
  have small : ∀ q : Euc n,
      Module.finrank ℝ (affineSpan ℝ (insert q (A : Set (Euc n)))).direction < n := by
    intro q
    rw [direction_affineSpan]
    have hle : vectorSpan ℝ (insert q (A : Set (Euc n))) ≤
        A.direction ⊔ Submodule.span ℝ {q - z0} := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (mem_insert_of_mem q hz0), Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      change w - z0 ∈ A.direction ⊔ Submodule.span ℝ {q - z0}
      rcases hw with rfl | hw
      · exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      · refine Submodule.mem_sup_left ?_
        exact AffineSubspace.vsub_mem_direction hw hz0
    have h1 := Submodule.finrank_mono hle
    have h2 := Submodule.finrank_add_le_finrank_add_finrank A.direction
      (Submodule.span ℝ {q - z0})
    have h3 : Module.finrank ℝ (Submodule.span ℝ {q - z0}) ≤ 1 := by
      have := finrank_span_le_card (R := ℝ) ({q - z0} : Set (Euc n))
      simpa using this
    have h4 := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
    omega
  obtain ⟨c, hc, hcA⟩ := exists_avoid ({a, b} : Finset (Euc n))
    (fun q => (affineSpan ℝ (insert q (A : Set (Euc n))) : Set (Euc n)))
    (ball x r) (fun q _ => ⟨isClosed_affine _, subset_empty_iff.1
      ((interior_mono inter_subset_left).trans (interior_affine_empty _ (small q)).subset)⟩)
    isOpen_ball ⟨x, mem_ball_self hr⟩
  have seg : ∀ q ∈ ball x r \ (A : Set (Euc n)),
      c ∉ affineSpan ℝ (insert q (A : Set (Euc n))) →
      segment ℝ q c ⊆ ball x r \ (A : Set (Euc n)) := by
    intro q hq hcq w hw
    refine ⟨(convex_ball x r).segment_subset hq.1 hc hw, fun hwA => ?_⟩
    rw [segment_eq_image_lineMap] at hw
    obtain ⟨t, -, rfl⟩ := hw
    rcases eq_or_ne t 0 with rfl | ht
    · rw [AffineMap.lineMap_apply_zero] at hwA
      exact hq.2 hwA
    apply hcq
    have hqS : q ∈ affineSpan ℝ (insert q (A : Set (Euc n))) :=
      subset_affineSpan ℝ _ (mem_insert _ _)
    have hwS : AffineMap.lineMap q c t ∈ affineSpan ℝ (insert q (A : Set (Euc n))) :=
      subset_affineSpan ℝ _ (mem_insert_of_mem _ hwA)
    have := AffineMap.lineMap_mem t⁻¹ hqS hwS
    have e : AffineMap.lineMap q (AffineMap.lineMap q c t) t⁻¹ = c := by
      rw [AffineMap.lineMap_apply_module', AffineMap.lineMap_apply_module',
        add_sub_cancel_right, smul_smul, inv_mul_cancel₀ ht, one_smul, sub_add_cancel]
    rwa [e] at this
  refine ⟨segment ℝ a c ∪ segment ℝ b c, union_subset (seg a ha ?_) (seg b hb ?_),
    Or.inl (left_mem_segment _ _ _), Or.inr (left_mem_segment _ _ _), ?_⟩
  · exact hcA a (Finset.mem_insert_self _ _)
  · exact hcA b (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  · exact (convex_segment a c).isPreconnected.union c (right_mem_segment _ _ _)
      (right_mem_segment _ _ _) (convex_segment b c).isPreconnected

theorem preconnected_diff (U : Set (Euc n)) (hU : IsOpen U) (hc : IsPreconnected U)
    (A : AffineSubspace ℝ (Euc n)) (hA : Module.finrank ℝ A.direction + 2 ≤ n) :
    IsPreconnected (U \ (A : Set (Euc n))) := by
  intro u v hu hv hsub hau hbv
  by_contra hcon
  have hdis : ∀ w ∈ U \ (A : Set (Euc n)), w ∈ u → w ∈ v → False :=
    fun w h1 h2 h3 => hcon ⟨w, h1, h2, h3⟩
  have hch : ∀ x, ∃ r > 0, x ∈ U → ball x r ⊆ U := by
    intro x
    by_cases hx : x ∈ U
    · obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 hU x hx
      exact ⟨r, hr, fun _ => h⟩
    · exact ⟨1, one_pos, fun h => absurd h hx⟩
  choose r hr hrU using hch
  have hint : interior (A : Set (Euc n)) = ∅ := interior_affine_empty A (by omega)
  have hTS : ∀ x ∈ U, ball x (r x) \ (A : Set (Euc n)) ⊆ U \ (A : Set (Euc n)) :=
    fun x hx => diff_subset_diff_left (hrU x hx)
  have hside : ∀ x ∈ U, ball x (r x) \ (A : Set (Euc n)) ⊆ u ∨
      ball x (r x) \ (A : Set (Euc n)) ⊆ v := by
    intro x hx
    by_contra h
    push_neg at h
    obtain ⟨a, ha, hau'⟩ := not_subset.1 h.1
    obtain ⟨b, hb, hbv'⟩ := not_subset.1 h.2
    obtain ⟨w, hw, hwu, hwv⟩ := ball_diff_preconnected A hA x (r x) (hr x) u v hu hv
      ((hTS x hx).trans hsub)
      ⟨b, hb, (hsub (hTS x hx hb)).resolve_right hbv'⟩
      ⟨a, ha, (hsub (hTS x hx ha)).resolve_left hau'⟩
    exact hdis w (hTS x hx hw) hwu hwv
  set Ou := ⋃ x ∈ {x | x ∈ U ∧ ball x (r x) \ (A : Set (Euc n)) ⊆ u}, ball x (r x) with hOu
  set Ov := ⋃ x ∈ {x | x ∈ U ∧ ball x (r x) \ (A : Set (Euc n)) ⊆ v}, ball x (r x) with hOv
  have hUsub : U ⊆ Ou ∪ Ov := by
    intro x hx
    rcases hside x hx with h | h
    · exact Or.inl (mem_biUnion (x := x) ⟨hx, h⟩ (mem_ball_self (hr x)))
    · exact Or.inr (mem_biUnion (x := x) ⟨hx, h⟩ (mem_ball_self (hr x)))
  have hinter : ∀ z, z ∈ Ou → z ∈ Ov → False := by
    intro z hz1 hz2
    obtain ⟨x, ⟨hx, hxu⟩, hzx⟩ := mem_iUnion₂.1 hz1
    obtain ⟨y, ⟨_, hyv⟩, hzy⟩ := mem_iUnion₂.1 hz2
    obtain ⟨w, hw, hwA⟩ := exists_avoid ({()} : Finset Unit) (fun _ => (A : Set (Euc n)))
      (ball x (r x) ∩ ball y (r y)) (fun _ _ => ⟨isClosed_affine _, subset_empty_iff.1
        ((interior_mono inter_subset_left).trans hint.subset)⟩)
      (isOpen_ball.inter isOpen_ball) ⟨z, hzx, hzy⟩
    have hwA' := hwA () (Finset.mem_singleton_self _)
    exact hdis w (hTS x hx ⟨hw.1, hwA'⟩) (hxu ⟨hw.1, hwA'⟩) (hyv ⟨hw.2, hwA'⟩)
  obtain ⟨a, haS, hau'⟩ := hau
  obtain ⟨b, hbS, hbv'⟩ := hbv
  have ha : a ∈ Ou := by
    rcases hUsub haS.1 with h | h
    · exact h
    obtain ⟨y, ⟨_, hyv⟩, hay⟩ := mem_iUnion₂.1 h
    exact (hdis a haS hau' (hyv ⟨hay, haS.2⟩)).elim
  have hb : b ∈ Ov := by
    rcases hUsub hbS.1 with h | h
    swap
    · exact h
    obtain ⟨y, ⟨_, hyu⟩, hby⟩ := mem_iUnion₂.1 h
    exact (hdis b hbS (hyu ⟨hby, hbS.2⟩) hbv').elim
  obtain ⟨z, _, hz1, hz2⟩ := hc Ou Ov (isOpen_biUnion fun _ _ => isOpen_ball)
    (isOpen_biUnion fun _ _ => isOpen_ball) hUsub ⟨a, haS.1, ha⟩ ⟨b, hbS.1, hb⟩
  exact hinter z hz1 hz2

theorem preconnected_diff_finset (U : Set (Euc n)) (hU : IsOpen U) (hc : IsPreconnected U)
    (s : Finset (AffineSubspace ℝ (Euc n)))
    (hs : ∀ A ∈ s, Module.finrank ℝ A.direction + 2 ≤ n) :
    IsOpen (U \ ⋃ A ∈ s, (A : Set (Euc n))) ∧
      IsPreconnected (U \ ⋃ A ∈ s, (A : Set (Euc n))) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ⟨hU, hc⟩
  | @insert A s _ ih =>
    obtain ⟨h1, h2⟩ := ih fun B hB => hs B (Finset.mem_insert_of_mem hB)
    have e : U \ ⋃ B ∈ insert A s, (B : Set (Euc n)) =
        (U \ ⋃ B ∈ s, (B : Set (Euc n))) \ (A : Set (Euc n)) := by
      rw [Finset.set_biUnion_insert, union_comm, diff_diff]
    rw [e]
    exact ⟨h1.sdiff (isClosed_affine A),
      preconnected_diff _ h1 h2 A (hs A (Finset.mem_insert_self _ _))⟩

theorem step_mem (x a : Euc n) (r : ℝ) (hr : 0 < r) :
    ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → x + t • a ∈ ball x r := by
  refine ⟨r / (‖a‖ + 1) / 2, by positivity, fun t ht hte => ?_⟩
  rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht]
  have h1 : t * ‖a‖ ≤ r / (‖a‖ + 1) / 2 * (‖a‖ + 1) :=
    mul_le_mul hte (by linarith) (norm_nonneg _) (by positivity)
  have h2 : r / (‖a‖ + 1) / 2 * (‖a‖ + 1) = r / 2 := by
    field_simp
    ring
  linarith

theorem aff_add (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (x v : Euc n) :
    L (x + v) = L x + L.linear v := by
  have := L.map_vadd x v
  simpa only [vadd_eq_add, add_comm] using this

/-- A preconnected set covered by finitely many closed sets which are disjoint on it lies in
one of them. -/
theorem subset_one {α X : Type*} [TopologicalSpace X] (S : Set X) (hS : IsPreconnected S)
    (hne : S.Nonempty) (s : Finset α) (F : α → Set X) (hF : ∀ a ∈ s, IsClosed (F a))
    (hcov : S ⊆ ⋃ a ∈ s, F a)
    (hd : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∀ z ∈ S, z ∈ F a → z ∈ F b → False) :
    ∃ a ∈ s, S ⊆ F a := by
  classical
  obtain ⟨y, hy⟩ := hne
  obtain ⟨a, ha, hya⟩ := mem_iUnion₂.1 (hcov hy)
  refine ⟨a, ha, fun z hz => ?_⟩
  by_contra hza
  have hB : IsClosed (⋃ b ∈ s.erase a, F b) :=
    isClosed_biUnion_finset fun b hb => hF b (Finset.mem_of_mem_erase hb)
  have hsub : S ⊆ F a ∪ ⋃ b ∈ s.erase a, F b := by
    intro w hw
    obtain ⟨b, hb, hwb⟩ := mem_iUnion₂.1 (hcov hw)
    by_cases h : b = a
    · exact Or.inl (h ▸ hwb)
    · exact Or.inr (mem_biUnion (Finset.mem_erase.2 ⟨h, hb⟩) hwb)
  obtain ⟨w, hw, hwa, hwb⟩ := isPreconnected_closed_iff.1 hS _ _ (hF a ha) hB hsub
    ⟨y, hy, hya⟩ ⟨z, hz, (hsub hz).resolve_left hza⟩
  obtain ⟨b, hb, hwb'⟩ := mem_iUnion₂.1 hwb
  exact hd a ha b (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm w hw hwa hwb'

/-- The zero set of the difference of two affine maps. -/
def Z (L L' : Euc n →ᵃ[ℝ] Euc (n + 1)) : AffineSubspace ℝ (Euc n) :=
  (affineSpan ℝ ({0} : Set (Euc (n + 1)))).comap (L - L')

theorem mem_Z (L L' : Euc n →ᵃ[ℝ] Euc (n + 1)) (y : Euc n) : y ∈ Z L L' ↔ L y = L' y := by
  unfold Z
  rw [AffineSubspace.mem_comap, AffineSubspace.mem_affineSpan_singleton]
  exact sub_eq_zero

/-- A cone collision is impossible on a piece, so the determinant is nonzero. -/
theorem D_ne_zero (U : Set (Euc n)) (p : Euc (n + 1)) (f : Euc n → Euc (n + 1))
    (hfp : ∀ y ∈ U, f y ≠ p)
    (hinj : ∀ y ∈ U, ∀ y' ∈ U, ∀ t t' : ℝ, 0 < t → 0 < t' →
      t • (f y - p) = t' • (f y' - p) → y = y')
    (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (O : Set (Euc n)) (hO : IsOpen O) (x : Euc n) (hx : x ∈ O)
    (hOU : O ⊆ U) (hf : EqOn f L O) : D p L x ≠ 0 := by
  intro h0
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hO x hx
  have hker := LinearMap.bot_lt_ker_of_det_eq_zero h0
  obtain ⟨h, hh, hh0⟩ := (Submodule.ne_bot_iff _).1 hker.ne'
  rw [LinearMap.mem_ker, coneMap_apply] at hh
  set w : Euc n := fun i => h i.succ with hw
  by_cases c : h 0 = 0
  · rw [c, zero_smul, zero_add] at hh
    have hw0 : w ≠ 0 := by
      intro e
      apply hh0
      funext i
      refine Fin.cases c (fun j => ?_) i
      exact congrFun e j
    obtain ⟨ε, hε, hst⟩ := step_mem x w r hr
    have hy := hsub (hst ε hε.le le_rfl)
    have e1 : f (x + ε • w) = f x := by
      rw [hf hy, hf hx, aff_add, map_smul, hh, smul_zero, add_zero]
    have := hinj x (hOU hx) (x + ε • w) (hOU hy) 1 1 one_pos one_pos (by rw [e1])
    have : ε • w = 0 := by simpa using this.symm
    exact hw0 ((smul_eq_zero.1 this).resolve_left hε.ne')
  · set a : Euc n := -(h 0)⁻¹ • w
    have hv : L x - p = L.linear a := by
      have h2 : h 0 • (L x - p) = -L.linear w := eq_neg_of_add_eq_zero_left hh
      have h3 := congrArg (fun z => (h 0)⁻¹ • z) h2
      simp only [smul_smul, inv_mul_cancel₀ c, one_smul, smul_neg] at h3
      rw [h3]
      change _ = L.linear (-(h 0)⁻¹ • w)
      rw [map_smul, neg_smul]
    obtain ⟨ε, hε, hst⟩ := step_mem x a r hr
    have hy := hsub (hst ε hε.le le_rfl)
    have e1 : f (x + ε • a) - p = (1 + ε) • (f x - p) := by
      rw [hf hy, hf hx, aff_add, map_smul, ← hv]
      module
    have := hinj x (hOU hx) (x + ε • a) (hOU hy) (1 + ε) 1 (by linarith) one_pos
      (by rw [e1, one_smul])
    have h4 : ε • a = 0 := by simpa using this.symm
    have ha : a = 0 := (smul_eq_zero.1 h4).resolve_left hε.ne'
    rw [ha, map_zero] at hv
    exact hfp x (hOU hx) (by rw [hf hx]; exact sub_eq_zero.1 hv)

/-- Crossing a wall does not change the sign of the determinant. -/
theorem wall_sign (U : Set (Euc n)) (p : Euc (n + 1)) (f : Euc n → Euc (n + 1))
    (hinj : ∀ y ∈ U, ∀ y' ∈ U, ∀ t t' : ℝ, 0 < t → 0 < t' →
      t • (f y - p) = t' • (f y' - p) → y = y')
    (Lp Lm : Euc n →ᵃ[ℝ] Euc (n + 1)) (x : Euc n) (r : ℝ) (hr : 0 < r)
    (hBU : ball x r ⊆ U) (φ : Euc n →ₗ[ℝ] ℝ) (a0 : Euc n) (ha0 : φ a0 = 1)
    (hp : ∀ y ∈ ball x r, 0 < φ (y - x) → f y = Lp y)
    (hm : ∀ y ∈ ball x r, φ (y - x) < 0 → f y = Lm y)
    (hx : Lm x = Lp x) (w : Euc (n + 1))
    (hlin : ∀ v, Lm.linear v = Lp.linear v - φ v • w)
    (hDp : D p Lp x ≠ 0) (hDm : D p Lm x ≠ 0) : signOf (D p Lm x) = signOf (D p Lp x) := by
  set Mp := coneMap (Lp x - p) Lp.linear with hMp
  obtain ⟨u, hu⟩ : ∃ u, Mp u = w := by
    have hbij := (LinearMap.equivOfDetNeZero Mp hDp).surjective w
    obtain ⟨u, hu⟩ := hbij
    exact ⟨u, hu⟩
  set u' : Euc n := fun i => u i.succ with hu'
  set ψ : Euc (n + 1) →ₗ[ℝ] ℝ := φ ∘ₗ LinearMap.funLeft ℝ ℝ Fin.succ with hψ
  have hfac : coneMap (Lm x - p) Lm.linear = Mp ∘ₗ (LinearMap.id + (-ψ).smulRight u) := by
    refine LinearMap.ext fun h => ?_
    have e : (Mp ∘ₗ (LinearMap.id + (-ψ).smulRight u)) h = Mp h - ψ h • w := by
      change Mp (h + (-ψ h) • u) = _
      rw [map_add, map_smul, hu, neg_smul, ← sub_eq_add_neg]
    rw [e, hMp, coneMap_apply, coneMap_apply, hx, hlin]
    change _ + (_ - φ (fun i => h i.succ) • w) = _ - φ (fun i => h i.succ) • w
    rw [add_sub_assoc]
  have hdet : D p Lm x = D p Lp x * (1 - φ u') := by
    unfold D
    rw [hfac, LinearMap.det_comp, det_id_add_smulRight, ← hMp]
    congr 1
  have hpos : 0 < 1 - φ u' := by
    by_contra hcon
    have hne : 1 - φ u' ≠ 0 := by
      intro e
      exact hDm (by rw [hdet, e, mul_zero])
    have hneg : 1 < φ u' := by
      have := lt_of_le_of_ne (not_lt.1 hcon) hne
      linarith
    set b : Euc n := -a0 with hb
    have hφb : φ b = -1 := by rw [hb, map_neg, ha0]
    obtain ⟨ε1, hε1, h1⟩ := step_mem x b r hr
    obtain ⟨ε2, hε2, h2⟩ := step_mem x ((2 : ℝ) • (b + u')) r hr
    set ε := min (min ε1 ε2) (1 / (2 * (|u 0| + 1))) with hε
    have hε0 : 0 < ε := lt_min (lt_min hε1 hε2) (by positivity)
    have hεu : |ε * u 0| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos hε0]
      have h3 : ε * |u 0| ≤ 1 / (2 * (|u 0| + 1)) * (|u 0| + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith) (abs_nonneg _) (by positivity)
      have h4 : 1 / (2 * (|u 0| + 1)) * (|u 0| + 1) = 1 / 2 := by
        field_simp
        ring
      linarith
    set c : ℝ := 1 + ε * u 0 with hc
    have hc2 : 1 / 2 ≤ c := by
      have := (abs_le.1 hεu).1
      linarith
    have hc0 : 0 < c := by linarith
    set a : Euc n := c⁻¹ • (b + u') with ha
    have hca : c • a = b + u' := by
      rw [ha, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
    have hy : x + ε • a ∈ ball x r := by
      have e : ε • a = (ε * c⁻¹ / 2) • ((2 : ℝ) • (b + u')) := by
        rw [ha, smul_smul, smul_smul]
        congr 1
        ring
      rw [e]
      have hci : c⁻¹ ≤ 2 := by
        rw [inv_le_comm₀ hc0 two_pos]
        linarith
      refine h2 _ (by have := inv_nonneg.2 hc0.le; positivity) ?_
      have h5 : ε * c⁻¹ ≤ ε2 * 2 :=
        mul_le_mul (le_trans (min_le_left _ _) (min_le_right _ _)) hci
          (inv_nonneg.2 hc0.le) (by linarith)
      linarith
    have hy' : x + ε • b ∈ ball x r :=
      h1 ε hε0.le (le_trans (min_le_left _ _) (min_le_left _ _))
    have hφa : 0 < φ a := by
      rw [ha, map_smul, map_add, hφb, smul_eq_mul]
      exact mul_pos (inv_pos.2 hc0) (by linarith)
    have hfy : f (x + ε • a) = Lp (x + ε • a) := by
      refine hp _ hy ?_
      rw [add_sub_cancel_left, map_smul, smul_eq_mul]
      exact mul_pos hε0 hφa
    have hfy' : f (x + ε • b) = Lm (x + ε • b) := by
      refine hm _ hy' ?_
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, hφb]
      linarith
    have hw : w = u 0 • (Lp x - p) + Lp.linear u' := by
      rw [← hu, hMp, coneMap_apply]
    have key : c • (f (x + ε • a) - p) = (1 : ℝ) • (f (x + ε • b) - p) := by
      have e1 : c • Lp.linear a = Lp.linear b + Lp.linear u' := by
        rw [← map_smul, hca, map_add]
      have e3 : Lp.linear (ε • a) = ε • Lp.linear a := map_smul _ _ _
      have e4 : Lm.linear (ε • b) = ε • Lp.linear b + ε • w := by
        rw [hlin, map_smul, map_smul, hφb, smul_eq_mul, mul_neg_one, neg_smul, sub_neg_eq_add]
      rw [one_smul, hfy, hfy', aff_add, aff_add, hx, e3, e4, hw]
      have e2 : c • (Lp x + ε • Lp.linear a - p) =
          c • (Lp x - p) + ε • (c • Lp.linear a) := by
        module
      rw [e2, e1, hc]
      module
    have := hinj _ (hBU hy) _ (hBU hy') c 1 hc0 one_pos key
    have hab : a = b := smul_right_injective (Euc n) hε0.ne' (add_left_cancel this)
    rw [hab, hφb] at hφa
    linarith
  unfold signOf
  rw [hdet]
  simp only [mul_pos_iff_of_pos_right hpos]

theorem proved : ∀ (n : ℕ) (U : Set (Euc n)), IsOpen U → IsPreconnected U →
      ∀ (p : Euc (n + 1)) (f : Euc n → Euc (n + 1)),
        IsPLMap (Subtype.val : U → Euc n) (fun y : U => f y.1) →
        (∀ y ∈ U, f y ≠ p) →
        (∀ y ∈ U, ∀ y' ∈ U, ∀ t t' : ℝ, 0 < t → 0 < t' → t • (f y - p) = t' • (f y' - p) → y = y') →
        ∃ s : ℤˣ, ∀ (W : Set (Euc n)) (L : Euc n →ᵃ[ℝ] Euc (n + 1)), IsOpen W → W ⊆ U →
          Set.EqOn f L W → ∀ x ∈ W,
            LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight (L x - p) +
              L.linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ)) ≠ 0 ∧
            signOf (LinearMap.det ((LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0).smulRight (L x - p) +
              L.linear.comp (LinearMap.funLeft ℝ ℝ Fin.succ))) = s := by
  classical
  intro n U hU hUc p f hpl hfp hinj
  obtain ⟨T, hcov, haff⟩ := hpl
  have haff' : ∀ σ : Finset (Euc n), ∃ L : Euc n →ᵃ[ℝ] Euc (n + 1),
      σ ∈ T → ∀ y ∈ U, y ∈ convexHull ℝ (σ : Set (Euc n)) → f y = L y := by
    intro σ
    by_cases h : σ ∈ T
    · obtain ⟨L, hL⟩ := haff σ h
      exact ⟨L, fun _ y hy hyc => hL ⟨y, hy⟩ hyc⟩
    · exact ⟨AffineMap.const ℝ (Euc n) 0, fun h' => absurd h' h⟩
  choose M hM using haff'
  set C : Finset (Euc n) → Set (Euc n) := fun σ => convexHull ℝ (σ : Set (Euc n)) with hC
  have hCc : ∀ σ, IsClosed (C σ) := fun σ => (σ.finite_toSet).isClosed_convexHull
  have hUT : ∀ y ∈ U, ∃ σ ∈ T, y ∈ C σ := by
    intro y hy
    have h := hcov (show y ∈ range (Subtype.val : U → Euc n) from ⟨⟨y, hy⟩, rfl⟩)
    obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 h
    exact ⟨σ, hσ, hyσ⟩
  set good := T.filter (fun σ => (interior (C σ ∩ U)).Nonempty) with hgood
  have hgoodT : ∀ σ ∈ good, σ ∈ T := fun σ h => (Finset.mem_filter.1 h).1
  have hUg : ∀ y ∈ U, ∃ σ ∈ good, y ∈ C σ := by
    intro y hy
    by_contra hcon
    have hO : IsOpen (U \ ⋃ σ ∈ good, C σ) :=
      hU.sdiff (isClosed_biUnion_finset fun σ _ => hCc σ)
    obtain ⟨z, hz, hzb⟩ := exists_avoid (T \ good) C (U \ ⋃ σ ∈ good, C σ) (fun σ hσ => by
        refine ⟨hCc σ, subset_empty_iff.1 ((interior_mono
          (inter_subset_inter_right _ diff_subset)).trans ?_)⟩
        obtain ⟨hσT, hσg⟩ := Finset.mem_sdiff.1 hσ
        rw [subset_empty_iff, ← not_nonempty_iff_eq_empty]
        exact fun h => hσg (Finset.mem_filter.2 ⟨hσT, h⟩)) hO
      ⟨y, hy, fun h => by
        obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 h
        exact hcon ⟨σ, hσ, hyσ⟩⟩
    obtain ⟨σ, hσ, hzσ⟩ := hUT z hz.1
    by_cases hg : σ ∈ good
    · exact hz.2 (mem_biUnion hg hzσ)
    · exact hzb σ (Finset.mem_sdiff.2 ⟨hσ, hg⟩) hzσ
  have hfull : ∀ O : Set (Euc n), IsOpen O → O.Nonempty → O ⊆ U →
      ∃ σ ∈ good, (interior (C σ ∩ O)).Nonempty := by
    intro O hO hne hOU
    by_contra hcon
    obtain ⟨z, hz, hzg⟩ := exists_avoid good C O (fun σ hσ => ⟨hCc σ, by
      rw [← not_nonempty_iff_eq_empty]
      exact fun h => hcon ⟨σ, hσ, h⟩⟩) hO hne
    obtain ⟨σ, hσ, hzσ⟩ := hUg z (hOU hz)
    exact hzg σ hσ hzσ
  set Ls := good.image M with hLs
  set Cl : (Euc n →ᵃ[ℝ] Euc (n + 1)) → Set (Euc n) :=
    fun L => ⋃ σ ∈ good.filter (fun σ => M σ = L), C σ with hCl
  have hClc : ∀ L, IsClosed (Cl L) := fun L => isClosed_biUnion_finset fun σ _ => hCc σ
  have hfCl : ∀ L, ∀ y ∈ U, y ∈ Cl L → f y = L y := by
    intro L y hy h
    obtain ⟨σ, hσ, hyσ⟩ := mem_iUnion₂.1 h
    obtain ⟨hg, rfl⟩ := Finset.mem_filter.1 hσ
    exact hM σ (hgoodT σ hg) y hy hyσ
  have hCsub : ∀ σ ∈ good, C σ ⊆ Cl (M σ) := fun σ hσ =>
    subset_biUnion_of_mem (u := C) (Finset.mem_filter.2 ⟨hσ, rfl⟩)
  have hUCl : U ⊆ ⋃ L ∈ Ls, Cl L := by
    intro y hy
    obtain ⟨σ, hσ, hyσ⟩ := hUg y hy
    exact mem_biUnion (Finset.mem_image_of_mem M hσ) (hCsub σ hσ hyσ)
  have hdense : ∀ O : Set (Euc n), IsOpen O → O.Nonempty → O ⊆ U →
      ∃ L ∈ Ls, (O ∩ interior (Cl L)).Nonempty := by
    intro O hO hne hOU
    obtain ⟨σ, hσ, z, hz⟩ := hfull O hO hne hOU
    refine ⟨M σ, Finset.mem_image_of_mem M hσ, z, (interior_subset hz).2, ?_⟩
    exact interior_mono (inter_subset_left.trans (hCsub σ hσ)) hz
  have hpiece : ∀ L ∈ Ls, ∃ O : Set (Euc n), IsOpen O ∧ O.Nonempty ∧ O ⊆ U ∧ O ⊆ Cl L := by
    intro L hL
    obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hL
    refine ⟨interior (C σ ∩ U), isOpen_interior, (Finset.mem_filter.1 hσ).2,
      interior_subset.trans inter_subset_right, ?_⟩
    exact interior_subset.trans (inter_subset_left.trans (hCsub σ hσ))
  have hDne : ∀ L ∈ Ls, ∀ x, D p L x ≠ 0 := by
    intro L hL x
    obtain ⟨O, hO, ⟨y, hy⟩, hOU, hOC⟩ := hpiece L hL
    rw [D_eq p L x y]
    exact D_ne_zero U p f hfp hinj L O hO y hy hOU fun z hz => hfCl L z (hOU hz) (hOC hz)
  set pairs := (Ls ×ˢ Ls).filter (fun q => q.1 ≠ q.2) with hpairs
  set Zs := pairs.image (fun q => Z q.1 q.2) with hZs
  have hZmem : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → Z L L' ∈ Zs := fun L hL L' hL' h =>
    Finset.mem_image.2 ⟨(L, L'), Finset.mem_filter.2 ⟨Finset.mk_mem_product hL hL', h⟩, rfl⟩
  set Bad := (Zs ∪ (Zs ×ˢ Zs).image (fun q => q.1 ⊓ q.2)).filter
    (fun A => Module.finrank ℝ A.direction + 2 ≤ n) with hBad
  have hBads : ∀ A ∈ Bad, Module.finrank ℝ A.direction + 2 ≤ n := fun A hA =>
    (Finset.mem_filter.1 hA).2
  set U0 := U \ ⋃ A ∈ Bad, (A : Set (Euc n)) with hU0
  obtain ⟨hU0o, hU0c⟩ := preconnected_diff_finset U hU hUc Bad hBads
  have hU0U : U0 ⊆ U := diff_subset
  have hU0d : ∀ O : Set (Euc n), IsOpen O → O.Nonempty → O ⊆ U → (O ∩ U0).Nonempty := by
    intro O hO hne hOU
    obtain ⟨z, hz, h⟩ := exists_avoid Bad (fun A => (A : Set (Euc n))) O (fun A hA =>
      ⟨isClosed_affine A, subset_empty_iff.1 ((interior_mono inter_subset_left).trans
        (interior_affine_empty A (by have := hBads A hA; omega)).subset)⟩) hO hne
    refine ⟨z, hz, hOU hz, fun hb => ?_⟩
    obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.1 hb
    exact h A hA hzA
  have hlocal : ∀ x ∈ U0, ∃ r > 0, ball x r ⊆ U0 ∧ ∃ s : ℤˣ, ∀ L ∈ Ls,
      (ball x r ∩ interior (Cl L)).Nonempty → signOf (D p L x) = s := by
    intro x hx
    set far := Zs.filter (fun A => x ∉ A) with hfar
    have hOo : IsOpen (U0 \ ⋃ A ∈ far, (A : Set (Euc n))) :=
      hU0o.sdiff (isClosed_biUnion_finset fun A _ => isClosed_affine A)
    have hxO : x ∈ U0 \ ⋃ A ∈ far, (A : Set (Euc n)) := by
      refine ⟨hx, fun h => ?_⟩
      obtain ⟨A, hA, hxA⟩ := mem_iUnion₂.1 h
      exact (Finset.mem_filter.1 hA).2 hxA
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hOo x hxO
    have hBU0 : ball x r ⊆ U0 := hsub.trans diff_subset
    have hBU : ball x r ⊆ U := hBU0.trans hU0U
    have hnear : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → ∀ z ∈ ball x r, L z = L' z → L x = L' x := by
      intro L hL L' hL' hne z hz he
      by_contra hcon
      refine (hsub hz).2 (mem_biUnion (x := Z L L') (Finset.mem_filter.2
        ⟨hZmem L hL L' hL' hne, fun h => hcon ((mem_Z _ _ _).1 h)⟩) ?_)
      exact (mem_Z _ _ _).2 he
    have side : ∀ S : Set (Euc n), IsPreconnected S → S.Nonempty → S ⊆ ball x r →
        (∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → ∀ z ∈ S, L z = L' z → False) →
        ∃ L0 ∈ Ls, S ⊆ Cl L0 := by
      intro S hS hne hSB hd
      refine subset_one S hS hne Ls Cl (fun L _ => hClc L) (hSB.trans (hBU.trans hUCl)) ?_
      intro L hL L' hL' h z hz h1 h2
      exact hd L hL L' hL' h z hz
        ((hfCl L z (hBU (hSB hz)) h1).symm.trans (hfCl L' z (hBU (hSB hz)) h2))
    refine ⟨r, hr, hBU0, ?_⟩
    by_cases hH : ∃ L1 ∈ Ls, ∃ L2 ∈ Ls, L1 ≠ L2 ∧ L1 x = L2 x
    swap
    · have hd : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → ∀ z ∈ ball x r, L z = L' z → False :=
        fun L hL L' hL' hne z hz he =>
          hH ⟨L, hL, L', hL', hne, hnear L hL L' hL' hne z hz he⟩
      obtain ⟨L0, hL0, hB⟩ := side (ball x r) (convex_ball x r).isPreconnected
        ⟨x, mem_ball_self hr⟩ Subset.rfl hd
      refine ⟨signOf (D p L0 x), fun L hL ⟨z, hz, hzL⟩ => ?_⟩
      by_cases h : L = L0
      · rw [h]
      exact (hd L hL L0 hL0 h z hz ((hfCl L z (hBU hz) (interior_subset hzL)).symm.trans
        (hfCl L0 z (hBU hz) (hB hz)))).elim
    obtain ⟨L1, hL1, L2, hL2, h12, hx12⟩ := hH
    have hcoord : ∃ i : Fin (n + 1),
        (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).comp
          (L1.linear - L2.linear) ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      apply h12
      refine AffineMap.ext fun y => ?_
      have hz : L1.linear (y - x) = L2.linear (y - x) := by
        funext i
        have := LinearMap.congr_fun (hcon i) (y - x)
        exact sub_eq_zero.1 this
      have e1 := aff_add L1 x (y - x)
      have e2 := aff_add L2 x (y - x)
      rw [add_sub_cancel] at e1 e2
      rw [e1, e2, hx12, hz]
    obtain ⟨i, hi⟩ := hcoord
    set φ : Euc n →ₗ[ℝ] ℝ :=
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) i).comp
        (L1.linear - L2.linear) with hφ
    obtain ⟨a0, ha0⟩ : ∃ a0, φ a0 = 1 := by
      obtain ⟨v, hv⟩ : ∃ v, φ v ≠ 0 := by
        by_contra hcon
        push_neg at hcon
        exact hi (LinearMap.ext hcon)
      exact ⟨(φ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩
    have hker : Module.finrank ℝ (LinearMap.ker φ) + 1 = n := by
      have h1 := LinearMap.finrank_range_add_finrank_ker φ
      have h2 : LinearMap.range φ = ⊤ := by
        rw [LinearMap.range_eq_top]
        intro t
        exact ⟨t • a0, by rw [map_smul, ha0, smul_eq_mul, mul_one]⟩
      rw [h2, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h1
      omega
    have hxbad : ∀ A ∈ Zs ∪ (Zs ×ˢ Zs).image (fun q => q.1 ⊓ q.2), x ∈ A →
        n < Module.finrank ℝ A.direction + 2 := by
      intro A hA hxA
      by_contra hcon
      exact hx.2 (mem_biUnion (x := A) (Finset.mem_filter.2 ⟨hA, not_lt.1 hcon⟩) hxA)
    have hZdim : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → L x = L' x →
        Module.finrank ℝ (Z L L').direction + 1 = n := by
      intro L hL L' hL' hne he
      have h1 := hxbad _ (Finset.mem_union_left _ (hZmem L hL L' hL' hne))
        ((mem_Z _ _ _).2 he)
      have h2 : Module.finrank ℝ (Z L L').direction < n := by
        have hle := Submodule.finrank_le (Z L L').direction
        rw [Module.finrank_fin_fun] at hle
        refine lt_of_le_of_ne hle fun e => hne ?_
        have htop : (Z L L').direction = ⊤ :=
          Submodule.eq_top_of_finrank_eq (by rw [e, Module.finrank_fin_fun])
        have hall : Z L L' = ⊤ :=
          (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨x, (mem_Z _ _ _).2 he⟩).1 htop
        refine AffineMap.ext fun y => (mem_Z _ _ _).1 ?_
        rw [hall]
        exact AffineSubspace.mem_top ℝ (Euc n) y
      omega
    have hwall_eq : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → L x = L' x →
        ∀ y, L y = L' y → φ (y - x) = 0 := by
      intro L hL L' hL' hne he y hy
      have hx1 : x ∈ Z L L' := (mem_Z _ _ _).2 he
      have hx2 : x ∈ Z L1 L2 := (mem_Z _ _ _).2 hx12
      have d1 := hZdim L hL L' hL' hne he
      have d2 := hZdim L1 hL1 L2 hL2 h12 hx12
      have hinf := hxbad _ (Finset.mem_union_right _ (Finset.mem_image.2
        ⟨(Z L L', Z L1 L2), Finset.mk_mem_product (hZmem L hL L' hL' hne)
          (hZmem L1 hL1 L2 hL2 h12), rfl⟩)) (show x ∈ Z L L' ⊓ Z L1 L2 from ⟨hx1, hx2⟩)
      have hdir := AffineSubspace.direction_inf_of_mem (k := ℝ) hx1 hx2
      rw [hdir] at hinf
      have e1 : (Z L L').direction ⊓ (Z L1 L2).direction = (Z L L').direction :=
        Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
      have e2 : (Z L L').direction = (Z L1 L2).direction :=
        Submodule.eq_of_le_of_finrank_le (e1 ▸ inf_le_right) (by omega)
      have hy1 : y -ᵥ x ∈ (Z L L').direction :=
        AffineSubspace.vsub_mem_direction ((mem_Z _ _ _).2 hy) hx1
      rw [e2, AffineSubspace.vsub_right_mem_direction_iff_mem hx2, mem_Z] at hy1
      have a1 := aff_add L1 x (y - x)
      have a2 := aff_add L2 x (y - x)
      rw [add_sub_cancel] at a1 a2
      have h3 : L1.linear (y - x) = L2.linear (y - x) := by
        have h4 := a1.symm.trans (hy1.trans a2)
        rw [hx12] at h4
        exact add_left_cancel h4
      exact sub_eq_zero.2 (congrFun h3 i)
    have hφdiff : ∀ y, φ (y - x) = φ y - φ x := fun y => map_sub _ _ _
    set Bp := ball x r ∩ {y | 0 < φ (y - x)} with hBp
    set Bm := ball x r ∩ {y | φ (y - x) < 0} with hBm
    have hBpc : IsPreconnected Bp := by
      refine ((convex_ball x r).inter ?_).isPreconnected
      have e : {y | 0 < φ (y - x)} = {y | φ x < φ y} := by
        ext y
        simp only [mem_setOf_eq, hφdiff, sub_pos]
      rw [e]
      exact convex_halfSpace_gt φ.isLinear _
    have hBmc : IsPreconnected Bm := by
      refine ((convex_ball x r).inter ?_).isPreconnected
      have e : {y | φ (y - x) < 0} = {y | φ y < φ x} := by
        ext y
        simp only [mem_setOf_eq, hφdiff, sub_neg]
      rw [e]
      exact convex_halfSpace_lt φ.isLinear _
    have hstepB : ∀ y ∈ ball x r, ∀ v : Euc n,
        ∃ ε > 0, ∀ t : ℝ, 0 ≤ t → t ≤ ε → y + t • v ∈ ball x r := by
      intro y hy v
      obtain ⟨r', hr', h'⟩ := Metric.isOpen_iff.1 isOpen_ball y hy
      obtain ⟨ε, hε, h⟩ := step_mem y v r' hr'
      exact ⟨ε, hε, fun t ht hte => h' (h t ht hte)⟩
    have hBpne : Bp.Nonempty := by
      obtain ⟨ε, hε, h⟩ := hstepB x (mem_ball_self hr) a0
      refine ⟨x + ε • a0, h ε hε.le le_rfl, ?_⟩
      change 0 < φ (x + ε • a0 - x)
      rw [add_sub_cancel_left, map_smul, ha0, smul_eq_mul, mul_one]
      exact hε
    have hBmne : Bm.Nonempty := by
      obtain ⟨ε, hε, h⟩ := hstepB x (mem_ball_self hr) (-a0)
      refine ⟨x + ε • -a0, h ε hε.le le_rfl, ?_⟩
      change φ (x + ε • -a0 - x) < 0
      rw [add_sub_cancel_left, map_smul, map_neg, ha0, smul_eq_mul]
      linarith
    have hdB : ∀ L ∈ Ls, ∀ L' ∈ Ls, L ≠ L' → ∀ z ∈ ball x r, L z = L' z → φ (z - x) = 0 :=
      fun L hL L' hL' hne z hz he =>
        hwall_eq L hL L' hL' hne (hnear L hL L' hL' hne z hz he) z he
    obtain ⟨Lp, hLp, hpC⟩ := side Bp hBpc hBpne inter_subset_left
      (fun L hL L' hL' hne z hz he => (ne_of_gt hz.2) (hdB L hL L' hL' hne z hz.1 he))
    obtain ⟨Lm, hLm, hmC⟩ := side Bm hBmc hBmne inter_subset_left
      (fun L hL L' hL' hne z hz he => (ne_of_lt hz.2) (hdB L hL L' hL' hne z hz.1 he))
    have hsign : signOf (D p Lm x) = signOf (D p Lp x) := by
      by_cases hpm : Lp = Lm
      · rw [hpm]
      have hclosed : ∀ (L : Euc n →ᵃ[ℝ] Euc (n + 1)) (v : Euc n), ∀ y ∈ ball x r,
          (∀ t : ℝ, 0 < t → y + t • v ∈ ball x r → y + t • v ∈ Cl L) → y ∈ Cl L := by
        intro L v y hy h
        obtain ⟨ε, hε, hin⟩ := hstepB y hy v
        have ht : Filter.Tendsto (fun t : ℝ => y + t • v) (𝓝[>] 0) (𝓝 y) := by
          have hc : Continuous (fun t : ℝ => y + t • v) := by fun_prop
          have := hc.tendsto 0
          rw [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        refine (hClc L).mem_of_tendsto ht ?_
        filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsWithin_Ioi' hε] with t ht0 ht1
        exact h t ht0 (hin t (le_of_lt ht0) ht1.2.le)
      have hzero : ∀ y ∈ ball x r, φ (y - x) = 0 → Lp y = Lm y := by
        intro y hy h0
        have h1 : y ∈ Cl Lp := by
          refine hclosed Lp a0 y hy fun t ht hm => hpC ⟨hm, ?_⟩
          change 0 < φ (y + t • a0 - x)
          rw [add_sub_right_comm, map_add, map_smul, h0, ha0, smul_eq_mul]
          linarith
        have h2 : y ∈ Cl Lm := by
          refine hclosed Lm (-a0) y hy fun t ht hm => hmC ⟨hm, ?_⟩
          change φ (y + t • -a0 - x) < 0
          rw [add_sub_right_comm, map_add, map_smul, map_neg, h0, ha0, smul_eq_mul]
          linarith
        exact (hfCl Lp y (hBU hy) h1).symm.trans (hfCl Lm y (hBU hy) h2)
      have hx0 : φ (x - x) = 0 := by rw [sub_self, map_zero]
      have hxpm : Lp x = Lm x := hzero x (mem_ball_self hr) hx0
      set w : Euc (n + 1) := Lp.linear a0 - Lm.linear a0 with hw
      have hlin0 : ∀ v, φ v = 0 → Lp.linear v = Lm.linear v := by
        intro v hv
        obtain ⟨ε, hε, hin⟩ := hstepB x (mem_ball_self hr) v
        have h1 := hzero (x + ε • v) (hin ε hε.le le_rfl)
          (by rw [add_sub_cancel_left, map_smul, hv, smul_zero])
        rw [aff_add, aff_add, hxpm, map_smul, map_smul] at h1
        exact smul_right_injective (Euc (n + 1)) hε.ne' (add_left_cancel h1)
      have hlin : ∀ v, Lm.linear v = Lp.linear v - φ v • w := by
        intro v
        have h1 := hlin0 (v - φ v • a0) (by
          rw [map_sub, map_smul, ha0, smul_eq_mul, mul_one, sub_self])
        rw [map_sub, map_sub, map_smul, map_smul] at h1
        have e : Lm.linear v =
            Lp.linear v - φ v • Lp.linear a0 + φ v • Lm.linear a0 := by
          rw [h1]
          abel
        rw [e, hw, smul_sub]
        abel
      exact wall_sign U p f hinj Lp Lm x r hr hBU φ a0 ha0
        (fun y hy h => hfCl Lp y (hBU hy) (hpC ⟨hy, h⟩))
        (fun y hy h => hfCl Lm y (hBU hy) (hmC ⟨hy, h⟩))
        hxpm.symm w hlin (hDne Lp hLp x) (hDne Lm hLm x)
    refine ⟨signOf (D p Lp x), fun L hL ⟨z, hz, hzL⟩ => ?_⟩
    obtain ⟨z', hz'B, hz'L, hz'0⟩ : ∃ z', z' ∈ ball x r ∧ z' ∈ Cl L ∧ φ (z' - x) ≠ 0 := by
      by_cases h0 : φ (z - x) = 0
      swap
      · exact ⟨z, hz, interior_subset hzL, h0⟩
      obtain ⟨r', hr', h'⟩ := Metric.isOpen_iff.1 (isOpen_ball.inter isOpen_interior)
        z (show z ∈ ball x r ∩ interior (Cl L) from ⟨hz, hzL⟩)
      obtain ⟨ε, hε, h⟩ := step_mem z a0 r' hr'
      have hm := h' (h ε hε.le le_rfl)
      refine ⟨_, hm.1, interior_subset hm.2, ?_⟩
      rw [add_sub_right_comm, map_add, map_smul, h0, ha0, smul_eq_mul, mul_one, zero_add]
      exact hε.ne'
    have hsame : ∀ L0 ∈ Ls, z' ∈ Cl L0 → L = L0 := by
      intro L0 hL0 h0
      by_contra hne
      exact hz'0 (hdB L hL L0 hL0 hne z' hz'B
        ((hfCl L z' (hBU hz'B) hz'L).symm.trans (hfCl L0 z' (hBU hz'B) h0)))
    rcases lt_or_gt_of_ne hz'0 with h | h
    · rw [hsame Lm hLm (hmC ⟨hz'B, h⟩)]
      exact hsign
    · rw [hsame Lp hLp (hpC ⟨hz'B, h⟩)]
  have hmain : ∃ s : ℤˣ, ∀ L ∈ Ls, ∀ x, signOf (D p L x) = s := by
    rcases U.eq_empty_or_nonempty with hE | hne
    · refine ⟨1, fun L hL => ?_⟩
      obtain ⟨O, _, ⟨y, hy⟩, hOU, _⟩ := hpiece L hL
      rw [hE] at hOU
      exact (hOU hy).elim
    obtain ⟨x1, -, hx1⟩ := hU0d U hU hne Subset.rfl
    set P : ℤˣ → Euc n → Prop := fun s x => ∃ r > 0, ball x r ⊆ U0 ∧ ∀ L ∈ Ls,
      (ball x r ∩ interior (Cl L)).Nonempty → signOf (D p L x1) = s with hP
    have hPloc : ∀ x ∈ U0, ∃ s, P s x := by
      intro x hx
      obtain ⟨r, hr, hsub, s, hs⟩ := hlocal x hx
      refine ⟨s, r, hr, hsub, fun L hL h => ?_⟩
      rw [D_eq p L x1 x]
      exact hs L hL h
    have hPmono : ∀ s x r, 0 < r → ball x r ⊆ U0 → (∀ L ∈ Ls,
        (ball x r ∩ interior (Cl L)).Nonempty → signOf (D p L x1) = s) →
        ∀ y ∈ ball x (r / 2), P s y := by
      intro s x r hr hsub h y hy
      have hb : ball y (r / 2) ⊆ ball x r := by
        refine ball_subset_ball' ?_
        rw [mem_ball] at hy
        linarith
      exact ⟨r / 2, by positivity, hb.trans hsub, fun L hL h' =>
        h L hL (h'.mono (inter_subset_inter_left _ hb))⟩
    obtain ⟨s1, hs1⟩ := hPloc x1 hx1
    refine ⟨s1, ?_⟩
    set A1 := {x | P s1 x} with hA1
    set A2 := {x | ∃ s, s ≠ s1 ∧ P s x} with hA2
    have o1 : IsOpen A1 := by
      rw [Metric.isOpen_iff]
      rintro x ⟨r, hr, hsub, h⟩
      exact ⟨r / 2, by positivity, fun y hy => hPmono s1 x r hr hsub h y hy⟩
    have o2 : IsOpen A2 := by
      rw [Metric.isOpen_iff]
      rintro x ⟨s, hs, r, hr, hsub, h⟩
      exact ⟨r / 2, by positivity, fun y hy => ⟨s, hs, hPmono s x r hr hsub h y hy⟩⟩
    have hdisj : ∀ x, x ∈ A1 → x ∈ A2 → False := by
      rintro x ⟨r1, hr1, hsub1, h1⟩ ⟨s, hs, r2, hr2, -, h2⟩
      have hm : 0 < min r1 r2 := lt_min hr1 hr2
      obtain ⟨L, hL, hne'⟩ := hdense (ball x (min r1 r2)) isOpen_ball ⟨x, mem_ball_self hm⟩
        (((ball_subset_ball (min_le_left _ _)).trans hsub1).trans hU0U)
      have a := h1 L hL (hne'.mono (inter_subset_inter_left _
        (ball_subset_ball (min_le_left _ _))))
      have b := h2 L hL (hne'.mono (inter_subset_inter_left _
        (ball_subset_ball (min_le_right _ _))))
      exact hs (b.symm.trans a)
    have hcov' : U0 ⊆ A1 ∪ A2 := by
      intro x hx
      obtain ⟨s, hs⟩ := hPloc x hx
      by_cases h : s = s1
      · exact Or.inl (show P s1 x from h ▸ hs)
      · exact Or.inr ⟨s, h, hs⟩
    have hall : ∀ x ∈ U0, P s1 x := by
      intro x hx
      rcases hcov' hx with h | h
      · exact h
      obtain ⟨z, _, hz1, hz2⟩ := hU0c A1 A2 o1 o2 hcov' ⟨x1, hx1, hs1⟩ ⟨x, hx, h⟩
      exact (hdisj z hz1 hz2).elim
    intro L hL y
    obtain ⟨O, hO, hOne, hOU, hOC⟩ := hpiece L hL
    obtain ⟨z, hzO, hz0⟩ := hU0d O hO hOne hOU
    obtain ⟨r, hr, -, h⟩ := hall z hz0
    rw [D_eq p L y x1]
    exact h L hL ⟨z, mem_ball_self hr, interior_maximal hOC hO hzO⟩
  obtain ⟨s, hs⟩ := hmain
  refine ⟨s, fun W L hW hWU heq x hx => ?_⟩
  obtain ⟨σ, hσ, z, hz⟩ := hfull W hW ⟨x, hx⟩ hWU
  have hL : L = M σ := by
    refine affine_eq_of_eqOn_open isOpen_interior ⟨z, hz⟩ fun y hy => ?_
    have h := interior_subset hy
    exact (heq h.2).symm.trans (hM σ (hgoodT σ hσ) y (hWU h.2) h.1)
  have hLm : L ∈ Ls := hL ▸ Finset.mem_image_of_mem M hσ
  exact ⟨hDne L hLm x, hs L hLm x⟩

end ImplicitAtlas.Full.EQ.MFWellPosed.Sign
end
