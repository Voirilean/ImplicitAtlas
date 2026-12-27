import Mathlib

/-!
Finite triangulations, barycentric subdivision in barycentric coordinates, and mesh estimates.
-/

noncomputable section
namespace ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison

open Finset

set_option maxHeartbeats 1000000

section Level
variable {V : Type} [Fintype V] [DecidableEq V]

def supp (w : V → ℝ) : Finset V := univ.filter fun i => w i ≠ 0

theorem mem_supp {w : V → ℝ} {i : V} : i ∈ supp w ↔ w i ≠ 0 := by
  simp [supp]

/-- The largest value of `w` outside `A`, or zero. -/
def outer (w : V → ℝ) (A : Finset V) : ℝ := Aᶜ.fold max 0 w

theorem outer_le_iff {w : V → ℝ} {A : Finset V} {c : ℝ} :
    outer w A ≤ c ↔ 0 ≤ c ∧ ∀ j ∉ A, w j ≤ c := by
  unfold outer
  rw [fold_max_le]
  simp

theorem le_outer {w : V → ℝ} {A : Finset V} {j : V} (hj : j ∉ A) : w j ≤ outer w A :=
  (outer_le_iff.1 le_rfl).2 j hj

theorem outer_nonneg (w : V → ℝ) (A : Finset V) : 0 ≤ outer w A := (outer_le_iff.1 le_rfl).1

/-- The barycentric coefficient of the face `A`. -/
def lvl (w : V → ℝ) (A : Finset V) : ℝ :=
  if h : A.Nonempty then max 0 (A.inf' h w - outer w A) else 0

theorem lvl_nonneg (w : V → ℝ) (A : Finset V) : 0 ≤ lvl w A := by
  unfold lvl
  split
  · exact le_max_left _ _
  · exact le_rfl

theorem lvl_pos {w : V → ℝ} {A : Finset V} (h : lvl w A ≠ 0) :
    A.Nonempty ∧ ∀ i ∈ A, ∀ j ∉ A, w j < w i := by
  unfold lvl at h
  split at h
  · rename_i hA
    refine ⟨hA, fun i hi j hj => ?_⟩
    have h1 : 0 < A.inf' hA w - outer w A := by
      by_contra hc
      exact h (max_eq_left (not_lt.1 hc))
    have h2 : A.inf' hA w ≤ w i := inf'_le w hi
    have h3 : w j ≤ outer w A := le_outer hj
    linarith
  · exact absurd rfl h

theorem lvl_subset_supp {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {A : Finset V} (h : lvl w A ≠ 0) :
    A ⊆ supp w := by
  intro i hi
  rw [mem_supp]
  by_cases hA : A = univ
  · subst hA
    unfold lvl at h
    split at h
    · rename_i hne
      intro h0
      have h1 : univ.inf' hne w ≤ 0 := h0 ▸ inf'_le w hi
      exact h (max_eq_left (by linarith [outer_nonneg w (univ : Finset V)]))
    · exact absurd rfl h
  · unfold lvl at h
    split at h
    · rename_i hne
      intro h0
      have h1 : A.inf' hne w ≤ 0 := h0 ▸ inf'_le w hi
      exact h (max_eq_left (by linarith [outer_nonneg w A]))
    · exact absurd rfl h

theorem lvl_chain {w : V → ℝ} {A B : Finset V} (hA : lvl w A ≠ 0) (hB : lvl w B ≠ 0) :
    A ⊆ B ∨ B ⊆ A := by
  by_contra h
  rw [not_or] at h
  obtain ⟨i, hiA, hiB⟩ := not_subset.1 h.1
  obtain ⟨j, hjB, hjA⟩ := not_subset.1 h.2
  have h1 := (lvl_pos hA).2 i hiA j hjA
  have h2 := (lvl_pos hB).2 j hjB i hiB
  exact lt_asymm h1 h2

theorem lvl_eq_zero_of_value {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) {A : Finset V} {i : V} (hi : i ∈ A)
    (h0 : w i = 0) : lvl w A = 0 := by
  by_contra h
  exact mem_supp.1 (lvl_subset_supp hw h hi) h0

/-- Peeling off the smallest positive value. -/
theorem lvl_step (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (hS : (supp w).Nonempty) (A : Finset V) :
    lvl w A = lvl (fun i => w i - if i ∈ supp w then (supp w).inf' hS w else 0) A +
      if A = supp w then (supp w).inf' hS w else 0 := by
  set S := supp w with hSdef
  set m := S.inf' hS w with hm
  set w' : V → ℝ := fun i => w i - if i ∈ S then m else 0 with hw'def
  have hmpos : 0 < m := by
    obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hS w
    rw [hm, he]
    exact lt_of_le_of_ne (hw i) (Ne.symm (mem_supp.1 (hSdef ▸ hi)))
  have h0 : ∀ i ∉ S, w i = 0 := fun i hi => by
    by_contra h
    exact hi (hSdef ▸ mem_supp.2 h)
  have hmle : ∀ i ∈ S, m ≤ w i := fun i hi => inf'_le w hi
  have hw'0 : ∀ i ∉ S, w' i = 0 := fun i hi => by
    simp only [hw'def, if_neg hi, h0 i hi, sub_zero]
  have hw'S : ∀ i ∈ S, w' i = w i - m := fun i hi => by simp only [hw'def, if_pos hi]
  have hw' : ∀ i, 0 ≤ w' i := fun i => by
    by_cases hi : i ∈ S
    · rw [hw'S i hi]; linarith [hmle i hi]
    · rw [hw'0 i hi]
  by_cases hA : A = S
  · rw [if_pos hA]
    obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hS w
    have h1 : lvl w' A = 0 := by
      refine lvl_eq_zero_of_value hw' (i := i) (hA ▸ hi) ?_
      rw [hw'S i hi, hm, he, sub_self]
    have hAne : A.Nonempty := hA ▸ hS
    have h2 : A.inf' hAne w = m := by
      rw [hm]; exact inf'_congr _ hA (fun _ _ => rfl)
    have h3 : outer w A = 0 := by
      refine le_antisymm (outer_le_iff.2 ⟨le_rfl, fun j hj => ?_⟩) (outer_nonneg _ _)
      rw [h0 j (hA ▸ hj)]
    rw [h1, zero_add, lvl, dif_pos hAne, h2, h3, sub_zero, max_eq_right hmpos.le]
  · rw [if_neg hA, add_zero]
    by_cases hsub : A ⊆ S
    · by_cases hne : A.Nonempty
      · obtain ⟨k, hkS, hkA⟩ := not_subset.1 (fun h => hA (Subset.antisymm hsub h))
        have h1 : A.inf' hne w' = A.inf' hne w - m := by
          refine le_antisymm ?_ (le_inf' _ _ fun i hi => ?_)
          · obtain ⟨i, hi, he⟩ := exists_mem_eq_inf' hne w
            refine (inf'_le w' hi).trans ?_
            rw [hw'S i (hsub hi), he]
          · rw [hw'S i (hsub hi)]
            linarith [inf'_le w hi]
        have h2 : outer w' A = outer w A - m := by
          have hk : m ≤ outer w A := (hmle k hkS).trans (le_outer hkA)
          refine le_antisymm (outer_le_iff.2 ⟨by linarith, fun j hj => ?_⟩) ?_
          · by_cases hjS : j ∈ S
            · rw [hw'S j hjS]; linarith [le_outer (w := w) hj]
            · rw [hw'0 j hjS]; linarith
          · have : outer w A ≤ outer w' A + m := by
              refine outer_le_iff.2 ⟨by linarith [outer_nonneg w' A], fun j hj => ?_⟩
              by_cases hjS : j ∈ S
              · have := le_outer (w := w') hj
                rw [hw'S j hjS] at this
                linarith
              · rw [h0 j hjS]; linarith [outer_nonneg w' A]
            linarith
        rw [lvl, lvl, dif_pos hne, dif_pos hne, h1, h2]
        congr 1
        ring
      · rw [lvl, lvl, dif_neg hne, dif_neg hne]
    · obtain ⟨i, hiA, hiS⟩ := not_subset.1 hsub
      rw [lvl_eq_zero_of_value hw hiA (h0 i hiS), lvl_eq_zero_of_value hw' hiA (hw'0 i hiS)]

theorem sum_lvl (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (i : V) :
    ∑ A ∈ univ.filter (fun A : Finset V => i ∈ A), lvl w A = w i := by
  suffices H : ∀ n, ∀ w : V → ℝ, (∀ i, 0 ≤ w i) → (supp w).card = n →
      ∑ A ∈ univ.filter (fun A : Finset V => i ∈ A), lvl w A = w i from H _ w hw rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hw hn
    by_cases hS : (supp w).Nonempty
    · set m := (supp w).inf' hS w with hm
      set w' : V → ℝ := fun i => w i - if i ∈ supp w then m else 0 with hw'def
      have hmle : ∀ j ∈ supp w, m ≤ w j := fun j hj => inf'_le w hj
      have hw' : ∀ j, 0 ≤ w' j := fun j => by
        simp only [hw'def]
        split
        · rename_i hj; linarith [hmle j hj]
        · rw [sub_zero]; exact hw j
      have hlt : (supp w').card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun j hj => ?_, fun h => ?_⟩
        · by_contra hjS
          have : w j = 0 := by
            by_contra h; exact hjS (mem_supp.2 h)
          exact mem_supp.1 hj (by simp only [hw'def, if_neg hjS, this, sub_zero])
        · obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' hS w
          refine mem_supp.1 (h hj) ?_
          simp only [hw'def, if_pos hj, hm, he, sub_self]
      have hrec := ih _ hlt w' hw' rfl
      rw [sum_congr rfl (fun A _ => lvl_step w hw hS A), sum_add_distrib]
      erw [hrec]
      rw [sum_ite_eq' (univ.filter (fun A : Finset V => i ∈ A)) (supp w) (fun _ => m)]
      simp only [mem_filter, mem_univ, true_and, hw'def]
      ring
    · have h0 : ∀ j, w j = 0 := fun j => by
        by_contra h
        exact hS ⟨j, mem_supp.2 h⟩
      rw [h0 i]
      refine sum_eq_zero fun A hA => ?_
      exact lvl_eq_zero_of_value hw (mem_filter.1 hA).2 (h0 i)

theorem lvl_zero (A : Finset V) : lvl (fun _ : V => (0 : ℝ)) A = 0 := by
  by_contra h
  obtain ⟨⟨i, hi⟩, _⟩ := lvl_pos h
  exact h (lvl_eq_zero_of_value (fun _ => le_rfl) hi rfl)

/-- A chain-supported nonnegative decomposition is the level decomposition. -/
theorem lvl_unique (c : Finset V → ℝ) (hc : ∀ A, 0 ≤ c A) (hc0 : c ∅ = 0)
    (hchain : ∀ A B, c A ≠ 0 → c B ≠ 0 → A ⊆ B ∨ B ⊆ A) (A : Finset V) :
    lvl (fun i => ∑ B ∈ univ.filter (fun B : Finset V => i ∈ B), c B) A = c A := by
  suffices H : ∀ n, ∀ c : Finset V → ℝ, (∀ A, 0 ≤ c A) → c ∅ = 0 →
      (∀ A B, c A ≠ 0 → c B ≠ 0 → A ⊆ B ∨ B ⊆ A) → (supp c).card = n → ∀ A,
      lvl (fun i => ∑ B ∈ univ.filter (fun B : Finset V => i ∈ B), c B) A = c A from
    H _ c hc hc0 hchain rfl A
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro c hc hc0 hchain hn A
    by_cases hC : (supp c).Nonempty
    · obtain ⟨M, hM, hmax⟩ := exists_max_image (supp c) card hC
      have hcM : c M ≠ 0 := mem_supp.1 hM
      have hcMpos : 0 < c M := lt_of_le_of_ne (hc M) (Ne.symm hcM)
      have hsub : ∀ B, c B ≠ 0 → B ⊆ M := fun B hB => by
        rcases hchain B M hB hcM with h | h
        · exact h
        · exact (eq_of_subset_of_card_le h (hmax B (mem_supp.2 hB))).symm ▸ Subset.rfl
      have hMne : M.Nonempty := by
        rcases M.eq_empty_or_nonempty with h | h
        · exact absurd (h ▸ hc0) hcM
        · exact h
      set w : V → ℝ := fun i => ∑ B ∈ univ.filter (fun B : Finset V => i ∈ B), c B with hwdef
      have hw : ∀ i, 0 ≤ w i := fun i => sum_nonneg fun B _ => hc B
      set c' : Finset V → ℝ := fun B => if B = M then 0 else c B with hc'def
      set w' : V → ℝ := fun i => ∑ B ∈ univ.filter (fun B : Finset V => i ∈ B), c' B with hw'def
      have hsplit : ∀ i, w i = w' i + if i ∈ M then c M else 0 := by
        intro i
        have : ∀ B, c B = c' B + if B = M then c M else 0 := fun B => by
          by_cases hB : B = M
          · simp [hc'def, hB]
          · simp [hc'def, hB]
        simp only [hwdef, hw'def]
        rw [sum_congr rfl (fun B _ => this B), sum_add_distrib,
          sum_ite_eq' (univ.filter (fun B : Finset V => i ∈ B)) M (fun _ => c M)]
        simp only [mem_filter, mem_univ, true_and]
      have hsupp : supp w = M := by
        ext i
        rw [mem_supp]
        constructor
        · intro h
          obtain ⟨B, hB, hB0⟩ := exists_ne_zero_of_sum_ne_zero h
          exact hsub B hB0 (mem_filter.1 hB).2
        · intro h
          refine ne_of_gt (lt_of_lt_of_le hcMpos ?_)
          exact single_le_sum (f := c) (fun B _ => hc B)
            (mem_filter.2 ⟨mem_univ M, h⟩)
      have hw'0 : ∀ i, 0 ≤ w' i := fun i => sum_nonneg fun B _ => by
        simp only [hc'def]; split
        · exact le_rfl
        · exact hc B
      have hex : ∃ i ∈ M, w' i = 0 := by
        by_cases hC' : ((supp c).erase M).Nonempty
        · obtain ⟨N, hN, hmaxN⟩ := exists_max_image ((supp c).erase M) card hC'
          have hcN : c N ≠ 0 := mem_supp.1 (mem_of_mem_erase hN)
          have hNM : N ≠ M := ne_of_mem_erase hN
          obtain ⟨i, hiM, hiN⟩ := not_subset.1 (fun h => hNM (Subset.antisymm (hsub N hcN) h))
          refine ⟨i, hiM, sum_eq_zero fun B hB => ?_⟩
          simp only [hc'def]
          split
          · rfl
          · rename_i hBM
            by_contra hB0
            have hBmem : B ∈ (supp c).erase M := mem_erase.2 ⟨hBM, mem_supp.2 hB0⟩
            have hBN : B ⊆ N := by
              rcases hchain B N hB0 hcN with h | h
              · exact h
              · exact (eq_of_subset_of_card_le h (hmaxN B hBmem)).symm ▸ Subset.rfl
            exact hiN (hBN (mem_filter.1 hB).2)
        · obtain ⟨i, hi⟩ := hMne
          refine ⟨i, hi, sum_eq_zero fun B _ => ?_⟩
          simp only [hc'def]
          split
          · rfl
          · rename_i hBM
            by_contra hB0
            exact hC' ⟨B, mem_erase.2 ⟨hBM, mem_supp.2 hB0⟩⟩
      have hS : (supp w).Nonempty := hsupp ▸ hMne
      have hm : (supp w).inf' hS w = c M := by
        obtain ⟨i, hiM, hi0⟩ := hex
        refine le_antisymm ?_ (le_inf' _ _ fun j hj => ?_)
        · refine (inf'_le w (hsupp.symm ▸ hiM : i ∈ supp w)).trans_eq ?_
          rw [hsplit, hi0, if_pos hiM, zero_add]
        · rw [hsplit, if_pos (hsupp ▸ hj)]
          linarith [hw'0 j]
      have hww' : (fun i => w i - if i ∈ supp w then (supp w).inf' hS w else 0) = w' := by
        funext i
        rw [hm, hsupp, hsplit i]
        ring
      have hlt : (supp c').card < n := by
        rw [← hn]
        refine card_lt_card ⟨fun B hB => ?_, fun h => ?_⟩
        · refine mem_supp.2 fun h0 => mem_supp.1 hB ?_
          simp only [hc'def]
          split
          · rfl
          · exact h0
        · exact mem_supp.1 (h hM) (by simp only [hc'def, if_pos])
      have hrec := ih _ hlt c' (fun B => by
          simp only [hc'def]; split
          · exact le_rfl
          · exact hc B)
        (by simp only [hc'def]; split <;> first | rfl | exact hc0)
        (fun B C hB hC => by
          refine hchain B C (fun h => hB ?_) (fun h => hC ?_)
          · simp only [hc'def]; split
            · rfl
            · exact h
          · simp only [hc'def]; split
            · rfl
            · exact h) rfl A
      rw [lvl_step w hw hS A, hww', hm, hsupp]
      erw [hrec]
      by_cases hAM : A = M
      · simp [hc'def, hAM]
      · simp [hc'def, hAM]
    · have h0 : ∀ B, c B = 0 := fun B => by
        by_contra h
        exact hC ⟨B, mem_supp.2 h⟩
      rw [h0 A]
      simp only [h0, sum_const_zero]
      exact lvl_zero A

theorem continuous_outer (A : Finset V) : Continuous fun w : V → ℝ => outer w A := by
  unfold outer
  induction Aᶜ using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    simp only [fold_insert ha]
    exact (continuous_apply a).max ih

theorem continuous_lvl (A : Finset V) : Continuous fun w : V → ℝ => lvl w A := by
  unfold lvl
  by_cases h : A.Nonempty
  · simp only [dif_pos h]
    refine continuous_const.max (Continuous.sub ?_ (continuous_outer A))
    exact Continuous.finset_inf'_apply h (fun i _ => continuous_apply i)
  · simp only [dif_neg h]
    exact continuous_const

end Level

/-! ### Triangulations -/

/-- The realization of a finite simplicial complex in barycentric coordinates. -/
def realSet {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) : Set (V → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ supp w ∈ F}

structure Tri (X : Type) [TopologicalSpace X] where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  F : Finset (Finset V)
  down : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F
  e : X ≃ₜ realSet F

attribute [instance] Tri.fin Tri.dec

variable {X : Type} [TopologicalSpace X]

def lam (T : Tri X) (x : X) : T.V → ℝ := (T.e x).1

theorem lam_nonneg (T : Tri X) (x : X) (v : T.V) : 0 ≤ lam T x v := (T.e x).2.1 v

theorem lam_sum (T : Tri X) (x : X) : ∑ v, lam T x v = 1 := (T.e x).2.2.1

theorem lam_supp (T : Tri X) (x : X) : supp (lam T x) ∈ T.F := (T.e x).2.2.2

theorem continuous_lam (T : Tri X) : Continuous (lam T) :=
  continuous_subtype_val.comp T.e.continuous

theorem lam_supp_nonempty (T : Tri X) (x : X) : (supp (lam T x)).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have h0 : ∀ v, lam T x v = 0 := fun v => by
    by_contra hv
    have : v ∈ supp (lam T x) := mem_supp.2 hv
    rw [h] at this
    exact not_mem_empty v this
  have := lam_sum T x
  simp only [h0, sum_const_zero] at this
  exact zero_ne_one this

theorem isCompact_realSet {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
    (down : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F) : IsCompact (realSet F) := by
  have h : realSet F = stdSimplex ℝ V ∩ ⋃ A ∈ F, {w | ∀ i ∉ A, w i = 0} := by
    ext w
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, Set.mem_iUnion₂.2 ⟨supp w, h3, fun i hi => ?_⟩⟩
      by_contra h
      exact hi (mem_supp.2 h)
    · rintro ⟨⟨h1, h2⟩, h3⟩
      obtain ⟨A, hA, hw⟩ := Set.mem_iUnion₂.1 h3
      refine ⟨h1, h2, down A hA _ fun i hi => ?_⟩
      by_contra h
      exact mem_supp.1 hi (hw i h)
  rw [h]
  refine (isCompact_stdSimplex V).inter_right
    (isClosed_biUnion_finset fun A _ => ?_)
  have : {w : V → ℝ | ∀ i ∉ A, w i = 0} = ⋂ i ∈ Aᶜ, {w | w i = 0} := by
    ext w
    simp
  rw [this]
  exact isClosed_biInter fun i _ => isClosed_eq (continuous_apply i) continuous_const

theorem Tri.compactSpace (T : Tri X) : CompactSpace X := by
  haveI : CompactSpace (realSet T.F) :=
    isCompact_iff_compactSpace.1 (isCompact_realSet T.F T.down)
  exact T.e.symm.compactSpace

theorem Tri.t2Space (T : Tri X) : T2Space X := T.e.symm.t2Space

/-! ### Barycentric subdivision -/

section Sub
variable {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V))
  (down : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F)

abbrev SV := {A : Finset V // A ∈ F ∧ A.Nonempty}

def SF : Finset (Finset (SV F)) :=
  univ.filter fun s => ∀ a ∈ s, ∀ b ∈ s, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1

theorem SF_down : ∀ A ∈ SF F, ∀ B ⊆ A, B ∈ SF F := by
  intro A hA B hB
  refine mem_filter.2 ⟨mem_univ _, fun a ha b hb => ?_⟩
  exact (mem_filter.1 hA).2 a (hB ha) b (hB hb)

def fwd (w : V → ℝ) : SV F → ℝ := fun a => (a.1.card : ℝ) * lvl w a.1

def bwd (μ : SV F → ℝ) : V → ℝ :=
  fun i => ∑ a ∈ univ.filter (fun a : SV F => i ∈ a.1), μ a / a.1.card

theorem card_ne (a : SV F) : (a.1.card : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.2 (card_ne_zero.2 a.2.2)

include down in
theorem lvl_face {w : V → ℝ} (hw : w ∈ realSet F) {A : Finset V} (h : lvl w A ≠ 0) :
    A ∈ F ∧ A.Nonempty :=
  ⟨down _ hw.2.2 _ (lvl_subset_supp hw.1 h), (lvl_pos h).1⟩

/-- Reindex a sum over all finite sets to the sum over faces. -/
theorem sum_faces (f : Finset V → ℝ) (hf : ∀ A, f A ≠ 0 → A ∈ F ∧ A.Nonempty) (p : Finset V → Prop)
    [DecidablePred p] :
    ∑ a ∈ univ.filter (fun a : SV F => p a.1), f a.1 = ∑ A ∈ univ.filter p, f A := by
  refine sum_bij_ne_zero (fun a _ _ => a.1) (fun a ha _ => ?_) (fun a _ _ b _ _ h => ?_)
    (fun A hA hA0 => ?_) (fun _ _ _ => rfl)
  · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩
  · exact Subtype.ext h
  · exact ⟨⟨A, hf A hA0⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hA).2⟩, hA0, rfl⟩

include down in
theorem bwd_fwd {w : V → ℝ} (hw : w ∈ realSet F) : bwd F (fwd F w) = w := by
  funext i
  unfold bwd fwd
  have h : ∀ a : SV F, (a.1.card : ℝ) * lvl w a.1 / a.1.card = lvl w a.1 := fun a => by
    field_simp [card_ne F a]
  rw [sum_congr rfl (fun a _ => h a),
    sum_faces F (lvl w) (fun A hA => lvl_face F down hw hA) (fun A => i ∈ A)]
  exact sum_lvl w hw.1 i

theorem sum_mem_eq (g : SV F → ℝ) :
    ∑ i, ∑ a ∈ univ.filter (fun a : SV F => i ∈ a.1), g a = ∑ a, (a.1.card : ℝ) * g a := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]

theorem sum_bwd (μ : SV F → ℝ) : ∑ i, bwd F μ i = ∑ a, μ a := by
  unfold bwd
  rw [sum_mem_eq F (fun a => μ a / a.1.card)]
  exact sum_congr rfl fun a _ => by field_simp [card_ne F a]

include down in
theorem fwd_mem {w : V → ℝ} (hw : w ∈ realSet F) : fwd F w ∈ realSet (SF F) := by
  refine ⟨fun a => mul_nonneg (Nat.cast_nonneg _) (lvl_nonneg _ _), ?_, ?_⟩
  · rw [← sum_bwd F (fwd F w), bwd_fwd F down hw, hw.2.1]
  · refine mem_filter.2 ⟨mem_univ _, fun a ha b hb => ?_⟩
    have ha' : (a.1.card : ℝ) * lvl w a.1 ≠ 0 := (mem_supp (w := fwd F w) (i := a)).1 ha
    have hb' : (b.1.card : ℝ) * lvl w b.1 ≠ 0 := (mem_supp (w := fwd F w) (i := b)).1 hb
    exact lvl_chain (right_ne_zero_of_mul ha') (right_ne_zero_of_mul hb')

theorem bwd_mem {μ : SV F → ℝ} (hμ : μ ∈ realSet (SF F)) (hd : ∀ A ∈ F, ∀ B ⊆ A, B ∈ F) :
    bwd F μ ∈ realSet F := by
  have hchain := (mem_filter.1 hμ.2.2).2
  have hne : (supp μ).Nonempty := by
    by_contra h
    have h0 : ∀ a, μ a = 0 := fun a => by
      by_contra ha
      exact h ⟨a, mem_supp.2 ha⟩
    have := hμ.2.1
    simp only [h0, sum_const_zero] at this
    exact zero_ne_one this
  obtain ⟨M, hM, hmax⟩ := exists_max_image (supp μ) (fun a => a.1.card) hne
  refine ⟨fun i => sum_nonneg fun a _ => div_nonneg (hμ.1 a) (Nat.cast_nonneg _),
    (sum_bwd F μ).trans hμ.2.1, hd M.1 M.2.1 _ fun i hi => ?_⟩
  have hi' : ∑ a ∈ univ.filter (fun a : SV F => i ∈ a.1), μ a / a.1.card ≠ 0 :=
    (mem_supp (w := bwd F μ) (i := i)).1 hi
  obtain ⟨a, ha, ha0⟩ := exists_ne_zero_of_sum_ne_zero hi'
  have hμa : μ a ≠ 0 := fun h => ha0 (by rw [h, zero_div])
  have haM : a.1 ⊆ M.1 := by
    rcases hchain a (mem_supp.2 hμa) M hM with h | h
    · exact h
    · exact (eq_of_subset_of_card_le h (hmax a (mem_supp.2 hμa))).symm ▸ Subset.rfl
  exact haM (mem_filter.1 ha).2

theorem fwd_bwd {μ : SV F → ℝ} (hμ : μ ∈ realSet (SF F)) : fwd F (bwd F μ) = μ := by
  have hchain := (mem_filter.1 hμ.2.2).2
  set c : Finset V → ℝ := fun A => if h : A ∈ F ∧ A.Nonempty then μ ⟨A, h⟩ / A.card else 0 with hc
  have hcS : ∀ a : SV F, c a.1 = μ a / a.1.card := fun a => by
    simp only [hc, dif_pos a.2, Subtype.coe_eta]
  have hcne : ∀ A, c A ≠ 0 → ∃ h : A ∈ F ∧ A.Nonempty, μ ⟨A, h⟩ ≠ 0 := by
    intro A hA
    by_cases h : A ∈ F ∧ A.Nonempty
    · refine ⟨h, fun h0 => hA ?_⟩
      simp only [hc, dif_pos h, h0, zero_div]
    · exact absurd (by simp only [hc, dif_neg h]) hA
  have hbwd : bwd F μ = fun i => ∑ B ∈ univ.filter (fun B : Finset V => i ∈ B), c B := by
    funext i
    rw [← sum_faces F c (fun A hA => (hcne A hA).choose) (fun B => i ∈ B)]
    exact sum_congr rfl fun a _ => (hcS a).symm
  funext a
  unfold fwd
  rw [hbwd, lvl_unique c (fun A => by
      simp only [hc]; split
      · exact div_nonneg (hμ.1 _) (Nat.cast_nonneg _)
      · exact le_rfl)
    (by simp only [hc]; exact dif_neg (fun h => by simpa using h.2))
    (fun A B hA hB => by
      obtain ⟨h1, h1'⟩ := hcne A hA
      obtain ⟨h2, h2'⟩ := hcne B hB
      exact hchain ⟨A, h1⟩ (mem_supp.2 h1') ⟨B, h2⟩ (mem_supp.2 h2')), hcS]
  field_simp [card_ne F a]

include down in
def subHomeo : realSet F ≃ₜ realSet (SF F) where
  toFun w := ⟨fwd F w.1, fwd_mem F down w.2⟩
  invFun μ := ⟨bwd F μ.1, bwd_mem F μ.2 down⟩
  left_inv w := Subtype.ext (bwd_fwd F down w.2)
  right_inv μ := Subtype.ext (fwd_bwd F μ.2)
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun a => ?_) _
    exact continuous_const.mul ((continuous_lvl a.1).comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine continuous_finset_sum _ fun a _ => ?_
    exact ((continuous_apply a).comp continuous_subtype_val).div_const _

end Sub

def Tri.sub (T : Tri X) : Tri X where
  V := SV T.F
  F := SF T.F
  down := SF_down T.F
  e := T.e.trans (subHomeo T.F T.down)

theorem lam_sub (T : Tri X) (x : X) (v : T.V) :
    lam T x v = ∑ a ∈ univ.filter (fun a : SV T.F => v ∈ a.1),
      lam T.sub x a / a.1.card :=
  (congrFun (bwd_fwd T.F T.down (T.e x).2) v).symm

/-! ### Mesh -/

/-- `T` subdivides `T0` with mesh at most `ε` and faces of size at most `N`. -/
def Fine (T0 T : Tri X) (ε : ℝ) (N : ℕ) : Prop :=
  ∃ p : T.V → (T0.V → ℝ), (∀ x, lam T0 x = ∑ v, lam T x v • p v) ∧
    (∀ A ∈ T.F, ∀ v ∈ A, ∀ w ∈ A, dist (p v) (p w) ≤ ε) ∧ (∀ A ∈ T.F, A.card ≤ N)

theorem fine_self (T : Tri X) : Fine T T 1 (Fintype.card T.V + 1) := by
  refine ⟨fun v => Pi.single v 1, fun x => ?_, fun A _ v _ w _ => ?_, fun A _ => ?_⟩
  · funext i
    rw [sum_apply]
    simp [Pi.single_apply]
  · refine (dist_pi_le_iff zero_le_one).2 fun i => ?_
    rw [Real.dist_eq, abs_le]
    have h : ∀ u : T.V, 0 ≤ (Pi.single u (1:ℝ) : T.V → ℝ) i ∧
        (Pi.single u (1:ℝ) : T.V → ℝ) i ≤ 1 := fun u => by
      rw [Pi.single_apply]; split <;> constructor <;> norm_num
    constructor <;> linarith [(h v).1, (h v).2, (h w).1, (h w).2]
  · exact (card_le_univ A).trans (Nat.le_succ _)

theorem chain_card_le {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) (N : ℕ)
    (hc : ∀ A ∈ F, A.card ≤ N) (s : Finset (SV F))
    (hchain : ∀ a ∈ s, ∀ b ∈ s, a.1 ⊆ b.1 ∨ b.1 ⊆ a.1) : s.card ≤ N := by
  have hinj : Set.InjOn (fun a : SV F => a.1.card) s := by
    intro a ha b hb h
    rcases hchain a ha b hb with h' | h'
    · exact Subtype.ext (eq_of_subset_of_card_le h' h.ge)
    · exact Subtype.ext (eq_of_subset_of_card_le h' h.le).symm
  have h1 : (s.image fun a : SV F => a.1.card) ⊆ Finset.Icc 1 N := by
    intro n hn
    obtain ⟨a, _, rfl⟩ := mem_image.1 hn
    exact mem_Icc.2 ⟨card_pos.2 a.2.2, hc a.1 a.2.1⟩
  have h2 := card_le_card h1
  rw [card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel] at h2
  exact h2

theorem fine_sub {T0 T : Tri X} {ε : ℝ} {N : ℕ} (hε : 0 ≤ ε) (hN : 1 ≤ N) (h : Fine T0 T ε N) :
    Fine T0 T.sub (((N:ℝ) - 1) / N * ε) N := by
  obtain ⟨p, hp, hd, hc⟩ := h
  set q : SV T.F → (T0.V → ℝ) := fun a => (a.1.card : ℝ)⁻¹ • ∑ v ∈ a.1, p v with hq
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN
  have hθ : 0 ≤ ((N:ℝ) - 1) / N := div_nonneg (by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN
    linarith) hNpos.le
  have key : ∀ a b : SV T.F, a.1 ⊆ b.1 → dist (q a) (q b) ≤ ((N:ℝ) - 1) / N * ε := by
    intro a b hab
    have hapos : (0:ℝ) < a.1.card := Nat.cast_pos.2 (card_pos.2 a.2.2)
    have hbpos : (0:ℝ) < b.1.card := Nat.cast_pos.2 (card_pos.2 b.2.2)
    have hdiff : q b - q a = (b.1.card : ℝ)⁻¹ • ∑ v ∈ b.1 \ a.1, (p v - q a) := by
      have h1 : ∑ v ∈ a.1, p v = (a.1.card : ℝ) • q a := by
        rw [hq]
        simp only
        rw [smul_inv_smul₀ hapos.ne']
      have h2 : q b = (b.1.card : ℝ)⁻¹ • (∑ v ∈ b.1 \ a.1, p v + (a.1.card : ℝ) • q a) := by
        rw [← h1, sum_sdiff hab]
      have h3 : ((b.1 \ a.1).card : ℝ) = b.1.card - a.1.card := by
        rw [card_sdiff hab, Nat.cast_sub (card_le_card hab)]
      rw [h2, sum_sub_distrib, sum_const, ← Nat.cast_smul_eq_nsmul ℝ, h3]
      have h4 : q a = (b.1.card : ℝ)⁻¹ • (b.1.card : ℝ) • q a := (inv_smul_smul₀ hbpos.ne' _).symm
      conv_lhs => arg 2; rw [h4]
      rw [← smul_sub]
      congr 1
      rw [sub_smul]
      abel
    have hnorm : ∀ v ∈ b.1 \ a.1, ‖p v - q a‖ ≤ ε := by
      intro v hv
      have e : p v - q a = (a.1.card : ℝ)⁻¹ • ∑ u ∈ a.1, (p v - p u) := by
        rw [hq]
        simp only
        rw [sum_sub_distrib, sum_const, smul_sub, ← Nat.cast_smul_eq_nsmul ℝ,
          inv_smul_smul₀ hapos.ne']
      rw [e, norm_smul, norm_inv, Real.norm_natCast, inv_mul_le_iff₀ hapos]
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun u hu => ?_
      rw [← dist_eq_norm]
      exact hd b.1 b.2.1 v (mem_sdiff.1 hv).1 u (hab hu)
    rw [dist_comm, dist_eq_norm, hdiff, norm_smul, norm_inv, Real.norm_natCast]
    have h5 : ‖∑ v ∈ b.1 \ a.1, (p v - q a)‖ ≤ ((b.1 \ a.1).card : ℝ) * ε := by
      refine (norm_sum_le _ _).trans ?_
      rw [← nsmul_eq_mul]
      exact sum_le_card_nsmul _ _ _ hnorm
    have h3 : ((b.1 \ a.1).card : ℝ) = b.1.card - a.1.card := by
      rw [card_sdiff hab, Nat.cast_sub (card_le_card hab)]
    have h6 : (b.1.card : ℝ)⁻¹ * (((b.1 \ a.1).card : ℝ) * ε) ≤ ((N:ℝ) - 1) / N * ε := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hε
      rw [h3, inv_mul_le_iff₀ hbpos]
      have hbN : (b.1.card : ℝ) ≤ N := by exact_mod_cast hc b.1 b.2.1
      have ha1 : (1:ℝ) ≤ a.1.card := by exact_mod_cast card_pos.2 a.2.2
      rw [mul_div_assoc', le_div_iff₀ hNpos]
      nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hbpos.le)) h6
  refine ⟨q, fun x => ?_, fun s hs a ha b hb => ?_, fun s hs => ?_⟩
  · have h1 : ∀ v : T.V, lam T x v • p v = ∑ a ∈ univ.filter (fun a : SV T.F => v ∈ a.1),
        (lam T.sub x a / a.1.card) • p v := fun v => by
      rw [lam_sub T x v, sum_smul]
    rw [hp x, sum_congr rfl (fun v _ => h1 v)]
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun (a : SV T.F) _ => ?_
    rw [sum_ite_mem, univ_inter, ← smul_sum, hq, div_eq_mul_inv, mul_smul]
  · rcases (mem_filter.1 hs).2 a ha b hb with h | h
    · exact key a b h
    · rw [dist_comm]; exact key b a h
  · exact chain_card_le T.F N hc s (mem_filter.1 hs).2

theorem exists_fine (T0 : Tri X) (δ : ℝ) (hδ : 0 < δ) :
    ∃ (T : Tri X) (ε : ℝ) (N : ℕ), ε ≤ δ ∧ Fine T0 T ε N := by
  set N := Fintype.card T0.V + 1 with hN
  set θ : ℝ := ((N:ℝ) - 1) / N with hθ
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
  have hθ0 : 0 ≤ θ := div_nonneg (by
    have : (1:ℝ) ≤ N := by exact_mod_cast hN1
    linarith) hNpos.le
  have hθ1 : θ < 1 := (div_lt_one hNpos).2 (by linarith)
  have h : ∀ r : ℕ, ∃ T : Tri X, Fine T0 T (θ ^ r) N := by
    intro r
    induction r with
    | zero => exact ⟨T0, by rw [pow_zero]; exact fine_self T0⟩
    | succ r ih =>
      obtain ⟨T, hT⟩ := ih
      refine ⟨T.sub, ?_⟩
      rw [pow_succ']
      exact fine_sub (pow_nonneg hθ0 r) hN1 hT
  obtain ⟨r, hr⟩ := exists_pow_lt_of_lt_one hδ hθ1
  obtain ⟨T, hT⟩ := h r
  exact ⟨T, θ ^ r, N, hr.le, hT⟩

/-- Points whose coordinates lie in a common face are close in the original coordinates. -/
theorem Fine.dist_le {T0 T : Tri X} {ε : ℝ} {N : ℕ} (h : Fine T0 T ε N) (x y : X) (A : Finset T.V)
    (hA : A ∈ T.F) (hx : ∀ v ∉ A, lam T x v = 0) (hy : ∀ v ∉ A, lam T y v = 0) :
    dist (lam T0 x) (lam T0 y) ≤ ε := by
  obtain ⟨p, hp, hd, _⟩ := h
  have hsum : ∀ z : X, (∀ v ∉ A, lam T z v = 0) → ∑ v ∈ A, lam T z v = 1 := by
    intro z hz
    rw [← lam_sum T z]
    exact sum_subset (subset_univ A) (fun v _ hv => hz v hv)
  have hrep : ∀ z : X, (∀ v ∉ A, lam T z v = 0) → lam T0 z = ∑ v ∈ A, lam T z v • p v := by
    intro z hz
    rw [hp z]
    exact (sum_subset (subset_univ A) (fun v _ hv => by rw [hz v hv, zero_smul])).symm
  rw [dist_eq_norm]
  have e : lam T0 x - lam T0 y =
      ∑ v ∈ A, ∑ u ∈ A, (lam T x v * lam T y u) • (p v - p u) := by
    have h1 : lam T0 x = ∑ v ∈ A, ∑ u ∈ A, (lam T x v * lam T y u) • p v := by
      rw [hrep x hx]
      refine sum_congr rfl fun v _ => ?_
      rw [← sum_smul, ← mul_sum, hsum y hy, mul_one]
    have h2 : lam T0 y = ∑ v ∈ A, ∑ u ∈ A, (lam T x v * lam T y u) • p u := by
      rw [hrep y hy, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_smul, ← sum_mul, hsum x hx, one_mul]
    rw [h1, h2, ← sum_sub_distrib]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun u _ => (smul_sub _ _ _).symm
  rw [e]
  refine (norm_sum_le _ _).trans ?_
  have h3 : ∀ v ∈ A, ‖∑ u ∈ A, (lam T x v * lam T y u) • (p v - p u)‖ ≤ lam T x v * ε := by
    intro v hv
    refine (norm_sum_le _ _).trans ?_
    have h4 : ∀ u ∈ A, ‖(lam T x v * lam T y u) • (p v - p u)‖ ≤ lam T x v * lam T y u * ε := by
      intro u hu
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (lam_nonneg _ _ _) (lam_nonneg _ _ _)),
        ← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (hd A hA v hv u hu)
        (mul_nonneg (lam_nonneg _ _ _) (lam_nonneg _ _ _))
    refine (sum_le_sum h4).trans (le_of_eq ?_)
    rw [← sum_mul, ← mul_sum, hsum y hy, mul_one]
  refine (sum_le_sum h3).trans (le_of_eq ?_)
  rw [← sum_mul, hsum x hx, one_mul]

end ImplicitAtlas.Impl.Full.XP.Completion.SteenrodAndComparison.NeighborhoodShadow.Comparison
