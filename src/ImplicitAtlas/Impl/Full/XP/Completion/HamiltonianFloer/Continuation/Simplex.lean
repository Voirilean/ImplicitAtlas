import ImplicitAtlas.Specs.Full.HF.ContinuationFamilies

/-!
# Affine simplex map laws (`SimplexMapLaws`)

Proves `ImplicitAtlas.Full.HF.SimplexMapLaws` (Pardon (10.1.1) and Definition 10.1.3):
identity, functoriality, vertex preservation, ordered-simplex preservation, and
agreement with `AN.FloerSimplex.faceMap` on ordered faces.
-/

noncomputable section

namespace ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation

open ImplicitAtlas.Full ImplicitAtlas.Full.HF

section Barycentric

/-- Telescoping sum of `simplexBary x` over indices `r` with `c ≤ r.val`. -/
theorem sum_simplexBary_ge {m : ℕ} (x : Fin m → ℝ) (c : ℕ) (hc : c ≤ m + 1) :
    (∑ r : Fin (m + 1), if c ≤ r.val then simplexBary x r else 0) =
      simplexExt x ⟨m + 1 - c, by omega⟩ := by
  suffices ∀ d c : ℕ, d = m + 1 - c → c ≤ m + 1 →
      (∑ r : Fin (m + 1), if c ≤ r.val then simplexBary x r else 0) =
        simplexExt x ⟨m + 1 - c, by omega⟩ from this (m + 1 - c) c rfl hc
  intro d
  induction d with
  | zero =>
    intro c hd hc
    have hcm : c = m + 1 := by omega
    subst hcm
    simp only [Nat.sub_self]
    rw [Finset.sum_eq_zero]
    · simp [simplexExt]
    · intro r _
      have hr : ¬ (m + 1 ≤ r.val) := not_le.mpr r.isLt
      simp [hr]
  | succ d ih =>
    intro c hd hc
    have hc_lt : c < m + 1 := by omega
    let r₀ : Fin (m + 1) := ⟨c, hc_lt⟩
    have hsplit :
        (∑ r : Fin (m + 1), if c ≤ r.val then simplexBary x r else 0) =
        simplexBary x r₀ + ∑ r : Fin (m + 1), if c + 1 ≤ r.val then simplexBary x r else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have h0 : (if c ≤ r₀.val then simplexBary x r₀ else 0) = simplexBary x r₀ := by
        simp [r₀]
      rw [h0]
      congr 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
      have h1 : (if c + 1 ≤ r₀.val then simplexBary x r₀ else 0) = 0 := by
        simp [r₀]
      rw [h1, zero_add]
      apply Finset.sum_congr rfl
      intro r hr
      have hne : r.val ≠ c := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      by_cases hcr : c ≤ r.val
      · have hcr1 : c + 1 ≤ r.val := by omega
        simp [hcr, hcr1]
      · have hcr1 : ¬ (c + 1 ≤ r.val) := by omega
        simp [hcr, hcr1]
    rw [hsplit, ih (c + 1) (by omega) (by omega)]
    unfold simplexBary
    have heq : (⟨m + 1 - (c + 1), by omega⟩ : Fin (m + 2)) = ⟨m - r₀.val, by omega⟩ :=
      Fin.ext (by dsimp [r₀]; omega)
    rw [heq]
    ring

/-- The barycentric coordinates of any `x : Fin m → ℝ` sum to `1`. -/
theorem sum_simplexBary {m : ℕ} (x : Fin m → ℝ) :
    (∑ r : Fin (m + 1), simplexBary x r) = 1 := by
  have h := sum_simplexBary_ge x 0 (Nat.zero_le _)
  simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at h
  rw [h]
  simp [simplexExt]

/-- Extended coordinates of `simplexMap f x` as a partial sum of `simplexBary x`. -/
theorem simplexExt_simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ)
    (t : Fin (n + 2)) :
    simplexExt (simplexMap f x) t =
      ∑ r : Fin (m + 1), if n + 1 - t.val ≤ (f r).val then simplexBary x r else 0 := by
  unfold simplexExt
  split_ifs with h0 h1
  · symm
    apply Finset.sum_eq_zero
    intro r _
    have : ¬ (n + 1 - t.val ≤ (f r).val) := by have := (f r).isLt; omega
    simp [this]
  · symm
    have : ∀ r : Fin (m + 1), n + 1 - t.val ≤ (f r).val := by
      intro r; omega
    simp only [this, ↓reduceIte]
    exact sum_simplexBary x
  · unfold simplexMap
    apply Finset.sum_congr rfl
    intro r _
    have hiff : n ≤ t.val - 1 + (f r).val ↔ n + 1 - t.val ≤ (f r).val := by omega
    simp [hiff]

/-- Barycentric coordinates of `simplexMap f x` push forward by summing fibers of `f`. -/
theorem simplexBary_simplexMap {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ)
    (s : Fin (n + 1)) :
    simplexBary (simplexMap f x) s =
      ∑ r : Fin (m + 1), if f r = s then simplexBary x r else 0 := by
  unfold simplexBary
  rw [simplexExt_simplexMap, simplexExt_simplexMap, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro r _
  have hs := s.isLt
  have h1 : n + 1 - (n + 1 - s.val) = s.val := by omega
  have h2 : n + 1 - (n - s.val) = s.val + 1 := by omega
  dsimp only
  rw [h1, h2]
  by_cases hfr : f r = s
  · rw [hfr]
    have ha : s.val ≤ s.val := le_rfl
    have hb : ¬ (s.val + 1 ≤ s.val) := by omega
    simp [ha, hb]
    rfl
  · have hne : (f r).val ≠ s.val := fun h => hfr (Fin.ext h)
    by_cases hle : s.val ≤ (f r).val
    · have hlt : s.val + 1 ≤ (f r).val := by omega
      simp [hfr, hle, hlt]
    · have hlt : ¬ (s.val + 1 ≤ (f r).val) := by omega
      simp [hfr, hle, hlt]

/-- On `AN.floerSimplex m`, extended coordinates are monotone. -/
theorem simplexExt_monotone {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ AN.floerSimplex m) :
    Monotone (simplexExt x) := by
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  change a.val ≤ b.val at hab
  unfold simplexExt
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact le_rfl
  · exact zero_le_one
  · exact (hx.2 _).1
  · omega
  · exact le_rfl
  · omega
  · omega
  · exact (hx.2 _).2
  · apply hx.1
    show a.val - 1 ≤ b.val - 1
    omega

/-- On `AN.floerSimplex m`, every barycentric coordinate is nonnegative. -/
theorem simplexBary_nonneg {m : ℕ} {x : Fin m → ℝ} (hx : x ∈ AN.floerSimplex m)
    (r : Fin (m + 1)) : 0 ≤ simplexBary x r := by
  unfold simplexBary
  apply sub_nonneg.mpr
  apply simplexExt_monotone hx
  show m - r.val ≤ m + 1 - r.val
  omega

/-- Extended coordinates of a vertex are an indicator step function. -/
theorem simplexExt_vertexPt {m : ℕ} (i : Fin (m + 1)) (t : Fin (m + 2)) :
    simplexExt (vertexPt i) t = if m + 1 - t.val ≤ i.val then 1 else 0 := by
  have hi := i.isLt
  have ht := t.isLt
  unfold simplexExt vertexPt AN.FloerSimplex.vertex
  by_cases h0 : t.val = 0
  · rw [dif_pos h0]
    have hnot : ¬ (m + 1 - t.val ≤ i.val) := by omega
    rw [if_neg hnot]
  · rw [dif_neg h0]
    by_cases h1 : t.val = m + 1
    · rw [dif_pos h1]
      have hle : m + 1 - t.val ≤ i.val := by omega
      rw [if_pos hle]
    · rw [dif_neg h1]
      dsimp only
      have hiff : m ≤ t.val - 1 + i.val ↔ m + 1 - t.val ≤ i.val := by omega
      simp only [hiff]

/-- Barycentric coordinates of a vertex are the Kronecker delta. -/
theorem simplexBary_vertexPt {m : ℕ} (i r : Fin (m + 1)) :
    simplexBary (vertexPt i) r = if r = i then 1 else 0 := by
  unfold simplexBary
  rw [simplexExt_vertexPt, simplexExt_vertexPt]
  have hi := i.isLt
  have hr := r.isLt
  dsimp only
  have h1 : m + 1 - (m + 1 - r.val) = r.val := by omega
  have h2 : m + 1 - (m - r.val) = r.val + 1 := by omega
  rw [h1, h2]
  by_cases hri : r = i
  · rw [hri]
    have ha : i.val ≤ i.val := le_rfl
    have hb : ¬ (i.val + 1 ≤ i.val) := by omega
    simp [ha, hb]
  · have hne : r.val ≠ i.val := fun h => hri (Fin.ext h)
    by_cases hle : r.val ≤ i.val
    · have hlt : r.val + 1 ≤ i.val := by omega
      simp [hri, hle, hlt]
    · have hlt : ¬ (r.val + 1 ≤ i.val) := by omega
      simp [hri, hle, hlt]

end Barycentric

section Laws

theorem simplexMap_id {m : ℕ} (x : Fin m → ℝ) :
    simplexMap (id : Fin (m + 1) → Fin (m + 1)) x = x := by
  funext j
  unfold simplexMap
  have hj := j.isLt
  have hcond : ∀ r : Fin (m + 1), (m ≤ j.val + r.val) ↔ (m - j.val ≤ r.val) := by
    intro r; omega
  simp only [id_eq, hcond]
  rw [sum_simplexBary_ge x (m - j.val) (by omega)]
  unfold simplexExt
  dsimp only
  have h1 : m + 1 - (m - j.val) ≠ 0 := by omega
  have h2 : m + 1 - (m - j.val) ≠ m + 1 := by omega
  rw [dif_neg h1, dif_neg h2]
  exact congrArg x (Fin.ext (by dsimp; omega))

theorem simplexMap_comp {m n k : ℕ}
    (g : Fin (n + 1) → Fin (k + 1)) (f : Fin (m + 1) → Fin (n + 1)) (x : Fin m → ℝ) :
    simplexMap g (simplexMap f x) = simplexMap (g ∘ f) x := by
  funext j
  change (∑ s : Fin (n + 1), if k ≤ j.val + (g s).val then simplexBary (simplexMap f x) s else 0) =
    ∑ r : Fin (m + 1), if k ≤ j.val + (g (f r)).val then simplexBary x r else 0
  simp_rw [simplexBary_simplexMap f x]
  have hstep :
      (∑ s : Fin (n + 1),
        if k ≤ j.val + (g s).val then
          ∑ r : Fin (m + 1), if f r = s then simplexBary x r else 0
        else 0) =
      ∑ s : Fin (n + 1), ∑ r : Fin (m + 1),
        if k ≤ j.val + (g s).val ∧ f r = s then simplexBary x r else 0 := by
    apply Finset.sum_congr rfl
    intro s _
    by_cases hgs : k ≤ j.val + (g s).val
    · rw [if_pos hgs]
      apply Finset.sum_congr rfl
      intro r _
      by_cases hfr : f r = s
      · rw [if_pos hfr, if_pos ⟨hgs, hfr⟩]
      · rw [if_neg hfr, if_neg (fun h => hfr h.2)]
    · rw [if_neg hgs]
      symm
      apply Finset.sum_eq_zero
      intro r _
      rw [if_neg (fun h => hgs h.1)]
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (f r))]
  have hrest :
      (∑ s ∈ Finset.univ.erase (f r),
        if k ≤ j.val + (g s).val ∧ f r = s then simplexBary x r else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro s hs
    have hne : f r ≠ s := Ne.symm (Finset.mem_erase.mp hs).1
    simp [hne]
  rw [hrest, add_zero]
  simp

theorem simplexMap_vertexPt {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1)) (i : Fin (m + 1)) :
    simplexMap f (vertexPt i) = vertexPt (f i) := by
  funext j
  unfold simplexMap
  simp_rw [simplexBary_vertexPt i]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have hrest :
      (∑ r ∈ Finset.univ.erase i,
        if n ≤ j.val + (f r).val then if r = i then (1 : ℝ) else 0 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    have hne : r ≠ i := (Finset.mem_erase.mp hr).1
    simp [hne]
  rw [hrest, add_zero]
  simp [vertexPt, AN.FloerSimplex.vertex]

theorem simplexMap_mem_floerSimplex {m n : ℕ} (f : Fin (m + 1) → Fin (n + 1))
    {x : Fin m → ℝ} (hx : x ∈ AN.floerSimplex m) :
    simplexMap f x ∈ AN.floerSimplex n := by
  constructor
  · intro a b hab
    change a.val ≤ b.val at hab
    unfold simplexMap
    apply Finset.sum_le_sum
    intro r _
    by_cases ha : n ≤ a.val + (f r).val
    · have hb : n ≤ b.val + (f r).val := by omega
      simp [ha, hb]
    · by_cases hb : n ≤ b.val + (f r).val
      · simp [ha, hb, simplexBary_nonneg hx r]
      · simp [ha, hb]
  · intro j
    unfold simplexMap
    constructor
    · apply Finset.sum_nonneg
      intro r _
      split_ifs
      · exact simplexBary_nonneg hx r
      · exact le_rfl
    · calc
        (∑ r : Fin (m + 1), if n ≤ j.val + (f r).val then simplexBary x r else 0)
            ≤ ∑ r : Fin (m + 1), simplexBary x r := by
          apply Finset.sum_le_sum
          intro r _
          split_ifs
          · exact le_rfl
          · exact simplexBary_nonneg hx r
        _ = 1 := sum_simplexBary x

/-- Tail helper: `simplexExt x ⟨m + 1 - r.val, _⟩ = AN.FloerSimplex.tail x r`. -/
theorem simplexExt_eq_tail {m : ℕ} (x : AN.FloerSimplex m) (r : Fin (m + 1)) :
    simplexExt x.val ⟨m + 1 - r.val, by omega⟩ = AN.FloerSimplex.tail x r := by
  have hr := r.isLt
  unfold simplexExt AN.FloerSimplex.tail
  dsimp only
  by_cases h0 : r.val = 0
  · have h1 : m + 1 - r.val = m + 1 := by omega
    have hne : m + 1 - r.val ≠ 0 := by omega
    rw [dif_neg hne, dif_pos h1, dif_pos h0]
  · have h1 : m + 1 - r.val ≠ 0 := by omega
    have h2 : m + 1 - r.val ≠ m + 1 := by omega
    rw [dif_neg h1, dif_neg h2, dif_neg h0]
    exact congrArg x.val (Fin.ext (by dsimp; omega))

theorem simplexMap_faceMap {m n : ℕ} (e : AN.FloerSimplex.Face m n) (x : AN.FloerSimplex m) :
    simplexMap e x.val = (AN.FloerSimplex.faceMap e x : Fin n → ℝ) := by
  funext j
  unfold simplexMap AN.FloerSimplex.faceMap
  dsimp only
  by_cases hex : ∃ r : Fin (m + 1), n ≤ j.val + (e r).val
  · classical
    let S : Finset (Fin (m + 1)) := Finset.univ.filter fun r => n ≤ j.val + (e r).val
    have hS : S.Nonempty := by
      obtain ⟨r, hr⟩ := hex
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r₀ : Fin (m + 1) := S.min' hS
    have hr₀_mem : r₀ ∈ S := Finset.min'_mem S hS
    have hr₀_cond : n ≤ j.val + (e r₀).val := (Finset.mem_filter.mp hr₀_mem).2
    have hiff : ∀ r : Fin (m + 1), (n ≤ j.val + (e r).val) ↔ (r₀.val ≤ r.val) := by
      intro r
      constructor
      · intro hr
        have hmem : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩
        exact Finset.min'_le S r hmem
      · intro hr
        have hmono : (e r₀).val ≤ (e r).val := e.monotone (show r₀ ≤ r from hr)
        omega
    simp only [hiff]
    rw [sum_simplexBary_ge x.val r₀.val (Nat.le_of_lt r₀.isLt), simplexExt_eq_tail x r₀]
    symm
    apply le_antisymm
    · apply Finset.sup'_le
      intro r _
      by_cases hr : r₀.val ≤ r.val
      · simp only [hr, ↓reduceIte]
        exact AN.FloerSimplex.tail_anti x (show r₀ ≤ r from hr)
      · simp only [hr, ↓reduceIte]
        exact (AN.FloerSimplex.tail_bounds x r₀).1
    · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ r₀))
      simp
  · push_neg at hex
    have hzero_l :
        (∑ r : Fin (m + 1), if n ≤ j.val + (e r).val then simplexBary x.val r else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro r _
      have : ¬ (n ≤ j.val + (e r).val) := not_le.mpr (hex r)
      simp [this]
    have hzero_r :
        (Finset.univ.sup' Finset.univ_nonempty fun r : Fin (m + 1) =>
          if n ≤ j.val + (e r).val then AN.FloerSimplex.tail x r else 0) = 0 := by
      apply le_antisymm
      · apply Finset.sup'_le
        intro r _
        have : ¬ (n ≤ j.val + (e r).val) := not_le.mpr (hex r)
        simp [this]
      · refine le_trans ?_ (Finset.le_sup' _ (Finset.mem_univ (0 : Fin (m + 1))))
        have : ¬ (n ≤ j.val + (e 0).val) := not_le.mpr (hex 0)
        simp [this]
    rw [hzero_l, hzero_r]

/-- Complete proof of `ImplicitAtlas.Full.HF.SimplexMapLaws`. -/
theorem simplexMapLaws_proved {m n k : ℕ} : SimplexMapLaws (n := n) (m := m) (k := k) :=
  ⟨simplexMap_id, simplexMap_comp, simplexMap_vertexPt,
    fun f _ hx => simplexMap_mem_floerSimplex f hx, simplexMap_faceMap⟩

end Laws

end ImplicitAtlas.Impl.Full.XP.Completion.HamiltonianFloer.Continuation
end

