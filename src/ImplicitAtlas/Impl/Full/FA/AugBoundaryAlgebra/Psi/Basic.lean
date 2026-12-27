import ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Defs
import ImplicitAtlas.Impl.Full.DR.CompactDual.Gamma

/-!
# The sum over maximal chains is a quasi-isomorphism (`XT3_FLOER_AUG_BDRY_PSI`)

The cellular complex of a diagram depending on the first vertex only computes the homotopy colimit.

1. The combinatorial core is about chains `C` of nonempty proper subsets of a finite set `V`
   carrying signs `s` on the edges of the cube with the anticommutation rule.  The relative
   boundary is exact below the top degree, and in top degree its cycles are the multiples of the
   signed sum of maximal chains.
2. A Boolean stratum `a` identifies the flags starting at `a` with such chains.
3. Peeling a minimal stratum at a time shows that the cone of `Psi` is acyclic.
-/

open CategoryTheory
open scoped DirectSum Classical

noncomputable section

namespace ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi

open ImplicitAtlas.Full.HA ImplicitAtlas.Full.FA.AugmentedCoherence.AugBoundaryClass

/-! ## 1. Chains of proper nonempty subsets -/

section Cube

variable {ι : Type} [DecidableEq ι] {M : Type} [AddCommGroup M]

omit [DecidableEq ι] in
lemma ins_comm {α : Type} [DecidableEq α] (a b : α) (t : Finset α) :
    insert a (insert b t) = insert b (insert a t) := by
  ext x
  simp only [Finset.mem_insert]
  tauto

lemma sum_eq_sum_of {α β : Type} [DecidableEq α] [AddCommMonoid β] {s₁ s₂ : Finset α}
    {f g : α → β} (h₁ : ∀ a ∈ s₁, a ∉ s₂ → f a = 0) (h₂ : ∀ a ∈ s₂, a ∉ s₁ → g a = 0)
    (h : ∀ a ∈ s₁, a ∈ s₂ → f a = g a) : ∑ a ∈ s₁, f a = ∑ a ∈ s₂, g a := by
  have e1 : ∑ a ∈ s₁ ∩ s₂, f a = ∑ a ∈ s₁, f a :=
    Finset.sum_subset Finset.inter_subset_left fun a ha hn =>
      h₁ a ha fun h2 => hn (Finset.mem_inter.2 ⟨ha, h2⟩)
  have e2 : ∑ a ∈ s₁ ∩ s₂, g a = ∑ a ∈ s₂, g a :=
    Finset.sum_subset Finset.inter_subset_right fun a ha hn =>
      h₂ a ha fun h1 => hn (Finset.mem_inter.2 ⟨h1, ha⟩)
  rw [← e1, ← e2]
  exact Finset.sum_congr rfl fun a ha => h a (Finset.mem_inter.1 ha).1 (Finset.mem_inter.1 ha).2

/-- `C` is a chain of nonempty proper subsets of `V`. -/
def IsCh (V : Finset ι) (C : Finset (Finset ι)) : Prop :=
  (∀ T ∈ C, T.Nonempty ∧ T ⊂ V) ∧ ∀ A ∈ C, ∀ B ∈ C, A ⊆ B ∨ B ⊆ A

/-- Supported on chains of length `p`. -/
def Supp (V : Finset ι) (p : ℕ) (x : Finset (Finset ι) → M) : Prop :=
  ∀ C, x C ≠ 0 → IsCh V C ∧ C.card = p

/-- The position of `T` in the chain `C`. -/
def pos (C : Finset (Finset ι)) (T : Finset ι) : ℕ := (C.filter (· ⊆ T)).card

/-- The relative boundary: delete one member of the chain. -/
def bd (V : Finset ι) (x : Finset (Finset ι) → M) (D : Finset (Finset ι)) : M :=
  ∑ T ∈ V.powerset \ D, ((-1 : ℤ) ^ pos (insert T D) T) • x (insert T D)

omit [DecidableEq ι] in
lemma IsCh.subset {V : Finset ι} {C C' : Finset (Finset ι)} (h : IsCh V C) (hC : C' ⊆ C) :
    IsCh V C' :=
  ⟨fun T hT => h.1 T (hC hT), fun A hA B hB => h.2 A (hC hA) B (hC hB)⟩

lemma IsCh.card_le {V : Finset ι} {n : ℕ} (hV : V.card = n + 1) {C : Finset (Finset ι)}
    (h : IsCh V C) : C.card ≤ n := by
  have : C.card ≤ (Finset.Ico 1 (n + 1)).card := by
    refine Finset.card_le_card_of_injOn Finset.card (fun T hT => ?_) (fun A hA B hB hAB => ?_)
    · obtain ⟨h1, h2⟩ := h.1 T hT
      have := Finset.card_lt_card h2
      have := h1.card_pos
      simp only [Finset.mem_coe, Finset.mem_Ico]
      omega
    · rcases h.2 A hA B hB with hs | hs
      · exact Finset.eq_of_subset_of_card_le hs hAB.ge
      · exact (Finset.eq_of_subset_of_card_le hs hAB.le).symm
  simpa using this

lemma Supp.add {V : Finset ι} {p : ℕ} {x y : Finset (Finset ι) → M} (hx : Supp V p x)
    (hy : Supp V p y) : Supp V p (x + y) := by
  intro C h
  by_cases h1 : x C = 0
  · exact hy C (fun h2 => h (by simp [h1, h2]))
  · exact hx C h1

lemma bd_add (V : Finset ι) (x y : Finset (Finset ι) → M) (D : Finset (Finset ι)) :
    bd V (x + y) D = bd V x D + bd V y D := by
  simp [bd, smul_add, Finset.sum_add_distrib]

lemma bd_sub (V : Finset ι) (x y : Finset (Finset ι) → M) (D : Finset (Finset ι)) :
    bd V (x - y) D = bd V x D - bd V y D := by
  simp [bd, smul_sub, Finset.sum_sub_distrib]

lemma bd_smul (V : Finset ι) (f : Finset (Finset ι) → ℤ) (c : M) (D : Finset (Finset ι)) :
    bd V (fun C => f C • c) D = bd V f D • c := by
  simp only [bd, Finset.sum_smul, smul_assoc]

lemma bd_supp {V : Finset ι} {p : ℕ} {x : Finset (Finset ι) → M} (hx : Supp V (p + 1) x) :
    Supp V p (bd V x) := by
  intro D h
  obtain ⟨T, hT, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨h1, h2⟩ := hx _ (fun h0 => h (by rw [h0, smul_zero]))
  refine ⟨h1.subset (Finset.subset_insert _ _), ?_⟩
  rw [Finset.card_insert_of_not_mem (Finset.mem_sdiff.1 hT).2] at h2
  omega

lemma pos_insert (C : Finset (Finset ι)) (T U : Finset ι) (hU : U ∉ C) :
    pos (insert U C) T = pos C T + (if U ⊆ T then 1 else 0) := by
  unfold pos
  rw [Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_not_mem (fun h => hU (Finset.mem_filter.1 h).1)]
  · simp

omit [DecidableEq ι] in
lemma ind_add {T U : Finset ι} [DecidableRel ((· ⊆ ·) : Finset ι → Finset ι → Prop)]
    (h : T ⊆ U ∨ U ⊆ T) (hne : T ≠ U) :
    (if T ⊆ U then 1 else 0) + (if U ⊆ T then 1 else 0) = 1 := by
  rcases h with h | h
  · rw [if_pos h, if_neg (fun h' => hne (Finset.Subset.antisymm h h'))]
  · rw [if_neg (fun h' => hne (Finset.Subset.antisymm h' h)), if_pos h]

lemma bd_bd {V : Finset ι} {p : ℕ} {x : Finset (Finset ι) → M} (hx : Supp V p x)
    (D : Finset (Finset ι)) : bd V (bd V x) D = 0 := by
  unfold bd
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_sigma']
  refine Finset.sum_involution (fun a _ => ⟨a.2, a.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨T, U⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    obtain ⟨⟨hTV, hTD⟩, hUV, hUT, hUD⟩ := h
    show _ • x (insert U (insert T D)) + _ • x (insert T (insert U D)) = 0
    rw [ins_comm T U, ← add_smul]
    by_cases h0 : x (insert U (insert T D)) = 0
    · rw [h0, smul_zero]
    have hcmp := (hx _ h0).1.2 T (by simp) U (by simp)
    have h1 := ind_add hcmp (Ne.symm hUT)
    have e1 : pos (insert U (insert T D)) U = pos (insert U D) U + (if T ⊆ U then 1 else 0) := by
      rw [ins_comm, pos_insert]
      simp [Ne.symm hUT, hTD]
    have e2 : pos (insert U (insert T D)) T = pos (insert T D) T + (if U ⊆ T then 1 else 0) := by
      rw [pos_insert]
      simp [hUT, hUD]
    have : (-1 : ℤ) ^ pos (insert T D) T * (-1) ^ pos (insert U (insert T D)) U +
        (-1) ^ pos (insert U D) U * (-1) ^ pos (insert U (insert T D)) T = 0 := by
      rw [← pow_add, ← pow_add, e1, e2]
      have : pos (insert U D) U + (pos (insert T D) T + (if U ⊆ T then 1 else 0)) =
          pos (insert T D) T + (pos (insert U D) U + (if T ⊆ U then 1 else 0)) + 1 ∨
          pos (insert T D) T + (pos (insert U D) U + (if T ⊆ U then 1 else 0)) =
          pos (insert U D) U + (pos (insert T D) T + (if U ⊆ T then 1 else 0)) + 1 := by
        omega
      rcases this with h | h
      · rw [h, pow_succ]
        ring
      · rw [h, pow_succ]
        ring
    rw [this, zero_smul]
  · rintro ⟨T, U⟩ h _ heq
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h
    exact h.2.2.1 (congrArg Sigma.fst heq)
  · rintro ⟨T, U⟩ h
    simp only [Finset.mem_sigma, Finset.mem_sdiff, Finset.mem_insert, not_or] at h ⊢
    exact ⟨⟨h.2.1, h.2.2.2⟩, h.1.1, Ne.symm h.2.2.1, h.1.2⟩
  · rintro ⟨T, U⟩ _
    rfl

variable (s : Finset ι → Finset ι → ℤˣ)

/-- The signed fundamental chain: the signed sum of the maximal chains. -/
def zc : ℕ → Finset ι → Finset (Finset ι) → ℤ
  | 0, V, C => if C = ∅ then (s ∅ V : ℤ) else 0
  | n + 1, V, C => ∑ v ∈ V, if V.erase v ∈ C then
      (s (V.erase v) V : ℤ) * zc n (V.erase v) (C.erase (V.erase v)) else 0

/-- The anticommutation rule on the squares of the cube `V`. -/
def Diamond (V : Finset ι) : Prop :=
  ∀ A B : Finset ι, A ⊆ B → B ⊆ V → B.card = A.card + 2 →
    ∑ v ∈ B \ A, ((s A (insert v A) : ℤ) * (s (insert v A) B : ℤ)) = 0

lemma zc_supp (n : ℕ) : ∀ (V : Finset ι), V.card = n + 1 → ∀ C, zc s n V C ≠ 0 →
    IsCh V C ∧ C.card = n := by
  induction n with
  | zero =>
    intro V _ C h
    simp only [zc] at h
    split at h
    · next hC =>
      subst hC
      exact ⟨⟨by simp, by simp⟩, rfl⟩
    · exact absurd rfl h
  | succ n ih =>
    intro V hV C h
    simp only [zc] at h
    obtain ⟨v, hv, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split at h
    · next hm =>
      have hm' : (V.erase v).card = n + 1 := by
        rw [Finset.card_erase_of_mem hv, hV]
        rfl
      obtain ⟨h1, h2⟩ := ih _ hm' _ (right_ne_zero_of_mul h)
      have hsub : V.erase v ⊂ V := Finset.erase_ssubset hv
      have hne : (V.erase v).Nonempty := Finset.card_pos.1 (by omega)
      refine ⟨⟨fun T hT => ?_, fun A hA B hB => ?_⟩, ?_⟩
      · by_cases hT' : T = V.erase v
        · subst hT'
          exact ⟨hne, hsub⟩
        · have := h1.1 T (Finset.mem_erase.2 ⟨hT', hT⟩)
          exact ⟨this.1, this.2.trans hsub⟩
      · by_cases hA' : A = V.erase v
        · by_cases hB' : B = V.erase v
          · exact Or.inl (by rw [hA', hB'])
          · refine Or.inr ?_
            rw [hA']
            exact (h1.1 B (Finset.mem_erase.2 ⟨hB', hB⟩)).2.subset
        · by_cases hB' : B = V.erase v
          · refine Or.inl ?_
            rw [hB']
            exact (h1.1 A (Finset.mem_erase.2 ⟨hA', hA⟩)).2.subset
          · exact h1.2 A (Finset.mem_erase.2 ⟨hA', hA⟩) B (Finset.mem_erase.2 ⟨hB', hB⟩)
      · have := Finset.card_erase_add_one hm
        omega
    · exact absurd rfl h

lemma zc_top (n : ℕ) (V : Finset ι) (hV : V.card = n + 2) {v : ι} (hv : v ∈ V)
    (C : Finset (Finset ι)) (hm : V.erase v ∈ C) :
    zc s (n + 1) V C =
      (s (V.erase v) V : ℤ) * zc s n (V.erase v) (C.erase (V.erase v)) := by
  show (∑ w ∈ V, _) = _
  rw [Finset.sum_eq_single v]
  · rw [if_pos hm]
  · intro w hw hwv
    split
    · by_contra hne
      have hw' : (V.erase w).card = n + 1 := by
        rw [Finset.card_erase_of_mem hw, hV]
        rfl
      have h1 := (zc_supp s n _ hw' _ (right_ne_zero_of_mul hne)).1
      have hne' : V.erase v ≠ V.erase w := fun h => hwv ((Finset.erase_inj V hw).1 h.symm)
      have h2 := (h1.1 _ (Finset.mem_erase.2 ⟨hne', hm⟩)).2
      have := Finset.card_lt_card h2
      rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hw] at this
      omega
    · rfl
  · exact fun h => absurd hv h

/-- A maximal chain of length `n` in an `(n+2)`-set with no coatom ends in a set of size `n`. -/
lemma chain_top {V : Finset ι} {n : ℕ} (hV : V.card = n + 2) {D : Finset (Finset ι)}
    (hD : IsCh V D) (hn : D.card = n) (hA : ∀ v ∈ V, V.erase v ∉ D) :
    (D.biUnion id).card = n ∧ (n ≠ 0 → D.biUnion id ∈ D) := by
  by_cases h0 : n = 0
  · subst h0
    rw [Finset.card_eq_zero] at hn
    subst hn
    simp
  have hle : ∀ T ∈ D, T.card ≤ n := by
    intro T hT
    have h1 := Finset.card_lt_card (hD.1 T hT).2
    by_contra h2
    have h3 : (V \ T).card = 1 := by
      rw [Finset.card_sdiff (hD.1 T hT).2.subset]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 h3
    have : T = V.erase v := by
      rw [Finset.erase_eq, ← hv, Finset.sdiff_sdiff_eq_self (hD.1 T hT).2.subset]
    have hvV : v ∈ V := (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1
    exact hA v hvV (this ▸ hT)
  have : ∃ T ∈ D, T.card = n := by
    by_contra h
    push_neg at h
    have : D.card ≤ (Finset.Ico 1 n).card := by
      refine Finset.card_le_card_of_injOn Finset.card (fun T hT => ?_) (fun A hA B hB hAB => ?_)
      · have := hle T hT
        have := h T hT
        have := (hD.1 T hT).1.card_pos
        simp only [Finset.mem_coe, Finset.mem_Ico]
        omega
      · rcases hD.2 A hA B hB with hs | hs
        · exact Finset.eq_of_subset_of_card_le hs hAB.ge
        · exact (Finset.eq_of_subset_of_card_le hs hAB.le).symm
    rw [hn, Nat.card_Ico] at this
    omega
  obtain ⟨T, hT, hTc⟩ := this
  have : D.biUnion id = T := by
    refine Finset.Subset.antisymm (Finset.biUnion_subset.2 fun A hA => ?_)
      (Finset.subset_biUnion_of_mem id hT)
    rcases hD.2 A hA T hT with h | h
    · exact h
    · have := hle A hA
      exact (Finset.eq_of_subset_of_card_le h (by omega)).ge
  rw [this]
  exact ⟨hTc, fun _ => hT⟩

/-- The fundamental chain is a relative cycle. -/
lemma bd_zc (n : ℕ) : ∀ (V : Finset ι), V.card = n + 1 → Diamond s V → ∀ D,
    bd V (zc s n V) D = 0 := by
  induction n with
  | zero =>
    intro V _ _ D
    refine Finset.sum_eq_zero fun T _ => ?_
    simp [zc, Finset.insert_ne_empty]
  | succ n ih =>
    intro V hV hd D
    by_cases hA : ∃ v ∈ V, V.erase v ∈ D
    · obtain ⟨v, hv, hm⟩ := hA
      have hmc : (V.erase v).card = n + 1 := by
        rw [Finset.card_erase_of_mem hv, hV]
        rfl
      have hmsub : V.erase v ⊆ V := Finset.erase_subset _ _
      have hdm : Diamond s (V.erase v) := fun A B h1 h2 h3 => hd A B h1 (h2.trans hmsub) h3
      have key : bd V (zc s (n + 1) V) D =
          (s (V.erase v) V : ℤ) * bd (V.erase v) (zc s n (V.erase v)) (D.erase (V.erase v)) := by
        unfold bd
        rw [Finset.mul_sum]
        refine sum_eq_sum_of ?_ ?_ ?_
        · intro T hT hnot
          obtain ⟨_, h2⟩ := Finset.mem_sdiff.1 hT
          have hTm : ¬ T ⊆ V.erase v := by
            intro h
            exact hnot (Finset.mem_sdiff.2
              ⟨Finset.mem_powerset.2 h, fun h' => h2 (Finset.mem_erase.1 h').2⟩)
          have h0 : zc s (n + 1) V (insert T D) = 0 := by
            rw [zc_top s n V hV hv _ (Finset.mem_insert_of_mem hm)]
            have : zc s n (V.erase v) ((insert T D).erase (V.erase v)) = 0 := by
              by_contra hne
              have h1 := (zc_supp s n _ hmc _ hne).1
              have hTne : T ≠ V.erase v := fun h => h2 (h ▸ hm)
              exact hTm (h1.1 T (Finset.mem_erase.2
                ⟨hTne, Finset.mem_insert_self _ _⟩)).2.subset
            rw [this, mul_zero]
          rw [h0, smul_zero]
        · intro T hT hnot
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hT
          rw [Finset.mem_powerset] at h1
          have hTm : T = V.erase v := by
            by_contra h
            refine hnot (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 (h1.trans hmsub), fun h' => ?_⟩)
            exact h2 (Finset.mem_erase.2 ⟨h, h'⟩)
          have : zc s n (V.erase v) (insert T (D.erase (V.erase v))) = 0 := by
            by_contra hne
            have h3 := (zc_supp s n _ hmc _ hne).1
            exact (h3.1 T (Finset.mem_insert_self _ _)).2.ne hTm
          rw [this, smul_zero, mul_zero]
        · intro T hT _
          obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hT
          have h3 := (Finset.mem_sdiff.1 ‹T ∈ (V.erase v).powerset \ D.erase (V.erase v)›).1
          rw [Finset.mem_powerset] at h3
          have hTne : T ≠ V.erase v := fun h => h2 (h ▸ hm)
          have hTsub : T ⊂ V.erase v := h3.ssubset_of_ne hTne
          have hins : (insert T D).erase (V.erase v) = insert T (D.erase (V.erase v)) :=
            Finset.erase_insert_of_ne hTne
          have hp : pos (insert T D) T = pos (insert T (D.erase (V.erase v))) T := by
            have : insert T D = insert (V.erase v) (insert T (D.erase (V.erase v))) := by
              rw [ins_comm, Finset.insert_erase hm]
            rw [this, pos_insert _ _ _ (by simp [hTne.symm]), if_neg hTsub.not_subset, add_zero]
          rw [zc_top s n V hV hv _ (Finset.mem_insert_of_mem hm), hins, hp]
          simp only [smul_eq_mul]
          ring
      rw [key, ih _ hmc hdm, mul_zero]
    · push_neg at hA
      by_cases hD : IsCh V D ∧ D.card = n
      swap
      · refine Finset.sum_eq_zero fun T hT => ?_
        have : zc s (n + 1) V (insert T D) = 0 := by
          by_contra hne
          obtain ⟨h1, h2⟩ := zc_supp s (n + 1) V hV _ hne
          rw [Finset.card_insert_of_not_mem (Finset.mem_sdiff.1 hT).2] at h2
          exact hD ⟨h1.subset (Finset.subset_insert _ _), by omega⟩
        rw [this, smul_zero]
      obtain ⟨hDc, hDn⟩ := hD
      obtain ⟨t, ht⟩ : ∃ t, t = D.biUnion id := ⟨_, rfl⟩
      have htop := chain_top hV hDc hDn hA
      rw [← ht] at htop
      obtain ⟨htcard, htD⟩ := htop
      have htV : t ⊆ V := by
        rw [ht]
        exact Finset.biUnion_subset.2 fun T hT => (hDc.1 T hT).2.subset
      have hsubt : ∀ T ∈ D, T ⊆ t := fun T hT => by
        rw [ht]
        exact Finset.subset_biUnion_of_mem id hT
      have hfac : ∃ K : ℤ, ∀ m : Finset ι, m.card = n + 1 → t ⊆ m →
          zc s n m D = (s t m : ℤ) * K := by
        cases n with
        | zero =>
          refine ⟨1, fun m _ _ => ?_⟩
          have hD0 : D = ∅ := Finset.card_eq_zero.1 hDn
          have ht0 : t = ∅ := Finset.card_eq_zero.1 htcard
          rw [hD0, ht0, mul_one]
          simp [zc]
        | succ k =>
          refine ⟨zc s k t (D.erase t), fun m hm htm => ?_⟩
          have : (m \ t).card = 1 := by
            rw [Finset.card_sdiff htm]
            omega
          obtain ⟨w, hw⟩ := Finset.card_eq_one.1 this
          have hwm : w ∈ m := (Finset.mem_sdiff.1 (hw ▸ Finset.mem_singleton_self w)).1
          have hte : m.erase w = t := by
            rw [Finset.erase_eq, ← hw, Finset.sdiff_sdiff_eq_self htm]
          have := zc_top s k m hm hwm D (by rw [hte]; exact htD (Nat.succ_ne_zero k))
          rwa [hte] at this
      obtain ⟨K, hK⟩ := hfac
      have himg : (V \ t).image V.erase ⊆ V.powerset \ D := by
        intro T hT
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hT
        exact Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 (Finset.erase_subset _ _),
          hA v (Finset.mem_sdiff.1 hv).1⟩
      have hsum : bd V (zc s (n + 1) V) D =
          ((-1 : ℤ) ^ (n + 1) * K) *
            ∑ v ∈ V \ t, ((s t (V.erase v) : ℤ) * (s (V.erase v) V : ℤ)) := by
        unfold bd
        rw [← Finset.sum_subset himg, Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun v hv => ?_
          obtain ⟨hvV, hvt⟩ := Finset.mem_sdiff.1 hv
          have hmD := hA v hvV
          have htm : t ⊆ V.erase v := fun x hx =>
            Finset.mem_erase.2 ⟨fun h => hvt (h ▸ hx), htV hx⟩
          have hmc : (V.erase v).card = n + 1 := by
            rw [Finset.card_erase_of_mem hvV, hV]
            rfl
          have hp : pos (insert (V.erase v) D) (V.erase v) = n + 1 := by
            unfold pos
            rw [Finset.filter_true_of_mem, Finset.card_insert_of_not_mem hmD, hDn]
            intro T hT
            rcases Finset.mem_insert.1 hT with rfl | hT
            · exact Finset.Subset.refl _
            · exact (hsubt T hT).trans htm
          rw [hp, zc_top s n V hV hvV _ (Finset.mem_insert_self _ _),
            Finset.erase_insert hmD, hK _ hmc htm, smul_eq_mul]
          ring
        · intro a ha b hb hab
          exact (Finset.erase_inj V (Finset.mem_sdiff.1 ha).1).1 hab
        · intro T hT hnot
          have h0 : zc s (n + 1) V (insert T D) = 0 := by
            by_contra hne
            simp only [zc] at hne
            obtain ⟨v, hv, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
            split at hne
            · next hm =>
              have hTv : T = V.erase v := by
                rcases Finset.mem_insert.1 hm with h | h
                · exact h.symm
                · exact absurd h (hA v hv)
              have h2 := right_ne_zero_of_mul hne
              rw [← hTv, Finset.erase_insert (Finset.mem_sdiff.1 hT).2] at h2
              have hmc : T.card = n + 1 := by
                rw [hTv, Finset.card_erase_of_mem hv, hV]
                rfl
              have h3 := (zc_supp s n _ hmc _ h2).1
              have htT : t ⊆ T := by
                rw [ht]
                exact Finset.biUnion_subset.2 fun U hU => (h3.1 U hU).2.subset
              refine hnot (Finset.mem_image.2 ⟨v, Finset.mem_sdiff.2 ⟨hv, fun hvt => ?_⟩, hTv.symm⟩)
              have := htT hvt
              rw [hTv] at this
              exact Finset.not_mem_erase _ _ this
            · exact hne rfl
          rw [h0, smul_zero]
      have h2 : (V \ t).card = 2 := by
        rw [Finset.card_sdiff htV]
        omega
      obtain ⟨a, b, hab, hVt⟩ := Finset.card_eq_two.1 h2
      have haV : a ∈ V ∧ a ∉ t := Finset.mem_sdiff.1 (by rw [hVt]; simp)
      have hbV : b ∈ V ∧ b ∉ t := Finset.mem_sdiff.1 (by rw [hVt]; simp)
      have hmem : ∀ x, (x ∈ V ∧ x ∉ t) ↔ (x = a ∨ x = b) := fun x => by
        rw [← Finset.mem_sdiff, hVt]
        simp
      have hera : ∀ a b : ι, a ≠ b → b ∈ V → b ∉ t → (∀ x, (x ∈ V ∧ x ∉ t) ↔ (x = a ∨ x = b)) →
          V.erase a = insert b t := by
        intro a b hab hbV hbt hmem
        ext x
        rw [Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro ⟨hxa, hxV⟩
          by_cases hxt : x ∈ t
          · exact Or.inr hxt
          · rcases (hmem x).1 ⟨hxV, hxt⟩ with h | h
            · exact absurd h hxa
            · exact Or.inl h
        · rintro (rfl | hxt)
          · exact ⟨hab.symm, hbV⟩
          · refine ⟨fun h => ?_, htV hxt⟩
            exact ((hmem a).2 (Or.inl rfl)).2 (h ▸ hxt)
      have e1 := hera a b hab hbV.1 hbV.2 hmem
      have e2 := hera b a hab.symm haV.1 haV.2 (fun x => by rw [hmem, or_comm])
      have hdia := hd t V htV (Finset.Subset.refl _) (by omega)
      rw [hVt, Finset.sum_pair hab] at hdia
      rw [hsum, hVt, Finset.sum_pair hab, e1, e2]
      linear_combination ((-1 : ℤ) ^ (n + 1) * K) * hdia

/-! ### The cone homotopy -/

/-- Insert `k` into the chain. -/
def hop (k : Finset ι) (x : Finset (Finset ι) → M) (D : Finset (Finset ι)) : M :=
  if k ∈ D then ((-1 : ℤ) ^ pos D k) • x (D.erase k) else 0

lemma bd_hop (V k : Finset ι) (hk : k ⊆ V) (x : Finset (Finset ι) → M) (D : Finset (Finset ι))
    (H : k ∈ D → ∀ T, x (insert T (D.erase k)) ≠ 0 → T ≠ k → T ⊆ k ∨ k ⊆ T) :
    bd V (hop k x) D + hop k (bd V x) D = x D := by
  by_cases hkD : k ∈ D
  swap
  · have h1 : hop k (bd V x) D = 0 := if_neg hkD
    rw [h1, add_zero]
    unfold bd
    rw [Finset.sum_eq_single k]
    · unfold hop
      rw [if_pos (Finset.mem_insert_self _ _), Finset.erase_insert hkD, smul_smul, ← pow_add,
        ← two_mul, pow_mul]
      simp
    · intro T _ hTk
      unfold hop
      rw [if_neg, smul_zero]
      rw [Finset.mem_insert]
      push_neg
      exact ⟨hTk.symm, hkD⟩
    · intro h
      exact absurd (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 hk, hkD⟩) h
  have hD : insert k (D.erase k) = D := Finset.insert_erase hkD
  have hk' : k ∉ D.erase k := Finset.not_mem_erase _ _
  have hset : V.powerset \ D.erase k = insert k (V.powerset \ D) := by
    ext T
    simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_powerset]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases h : T = k
      · exact Or.inl h
      · exact Or.inr ⟨h1, fun h3 => h2 ⟨h, h3⟩⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hk, fun h => h.1 rfl⟩
      · exact ⟨h1, fun h => h2 h.2⟩
  have e2 : hop k (bd V x) D = x D + ∑ T ∈ V.powerset \ D,
      (((-1 : ℤ) ^ pos D k) * (-1) ^ pos (insert T (D.erase k)) T) • x (insert T (D.erase k)) := by
    unfold hop bd
    rw [if_pos hkD, hset, Finset.sum_insert (by simp [hkD]), smul_add, Finset.smul_sum]
    congr 1
    · rw [hD, smul_smul, ← pow_add, ← two_mul, pow_mul]
      simp
    · exact Finset.sum_congr rfl fun T _ => smul_smul _ _ _
  have e1 : bd V (hop k x) D = ∑ T ∈ V.powerset \ D,
      (((-1 : ℤ) ^ pos (insert T D) T) * (-1) ^ pos (insert T D) k) •
        x (insert T (D.erase k)) := by
    unfold bd hop
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTk : T ≠ k := fun h => (Finset.mem_sdiff.1 hT).2 (h ▸ hkD)
    rw [if_pos (Finset.mem_insert_of_mem hkD), Finset.erase_insert_of_ne hTk, smul_smul]
  rw [e1, e2, add_left_comm, ← Finset.sum_add_distrib, Finset.sum_eq_zero, add_zero]
  intro T hT
  rw [← add_smul]
  by_cases hx : x (insert T (D.erase k)) = 0
  · rw [hx, smul_zero]
  have hTD := (Finset.mem_sdiff.1 hT).2
  have hTk : T ≠ k := fun h => hTD (h ▸ hkD)
  have hcmp := H hkD T hx hTk
  have p1 : pos (insert T D) T = pos (insert T (D.erase k)) T + (if k ⊆ T then 1 else 0) := by
    have : insert T D = insert k (insert T (D.erase k)) := by rw [ins_comm, hD]
    rw [this, pos_insert]
    simp [hTk.symm]
  have p2 : pos (insert T D) k = pos D k + (if T ⊆ k then 1 else 0) := pos_insert _ _ _ hTD
  have : (-1 : ℤ) ^ pos (insert T D) T * (-1) ^ pos (insert T D) k +
      (-1) ^ pos D k * (-1) ^ pos (insert T (D.erase k)) T = 0 := by
    have h1 := ind_add hcmp hTk
    rw [← pow_add, ← pow_add, p1, p2]
    have : pos (insert T (D.erase k)) T + (if k ⊆ T then 1 else 0) +
        (pos D k + (if T ⊆ k then 1 else 0)) =
        pos D k + pos (insert T (D.erase k)) T + 1 := by omega
    rw [this, pow_succ]
    ring
  rw [this, zero_smul]

lemma hop_supp {V k : Finset ι} {p : ℕ} (hkV : k ⊂ V) (hkne : k.Nonempty)
    {x : Finset (Finset ι) → M} (hx : Supp V p x)
    (hcmp : ∀ C, x C ≠ 0 → ∀ T ∈ C, T ⊆ k ∨ k ⊆ T) : Supp V (p + 1) (hop k x) := by
  intro D h
  unfold hop at h
  split at h
  swap
  · exact absurd rfl h
  next hkD =>
  have h' : x (D.erase k) ≠ 0 := fun h0 => h (by rw [h0, smul_zero])
  obtain ⟨h1, h2⟩ := hx _ h'
  refine ⟨⟨fun T hT => ?_, fun A hA B hB => ?_⟩, ?_⟩
  · by_cases hTk : T = k
    · subst hTk
      exact ⟨hkne, hkV⟩
    · exact h1.1 T (Finset.mem_erase.2 ⟨hTk, hT⟩)
  · by_cases hAk : A = k
    · by_cases hBk : B = k
      · exact Or.inl (by rw [hAk, hBk])
      · rcases hcmp _ h' B (Finset.mem_erase.2 ⟨hBk, hB⟩) with hh | hh
        · exact Or.inr (hAk ▸ hh)
        · exact Or.inl (hAk ▸ hh)
    · by_cases hBk : B = k
      · rcases hcmp _ h' A (Finset.mem_erase.2 ⟨hAk, hA⟩) with hh | hh
        · exact Or.inl (hBk ▸ hh)
        · exact Or.inr (hBk ▸ hh)
      · exact h1.2 A (Finset.mem_erase.2 ⟨hAk, hA⟩) B (Finset.mem_erase.2 ⟨hBk, hB⟩)
  · rw [← Finset.card_erase_add_one hkD, h2]

/-- Cycles avoiding the coatom `V \ {k0}` bound: cone off the sets containing `k0`. -/
lemma cone_exact (V : Finset ι) (n : ℕ) (hV : V.card = n + 2) {k0 : ι} (hk0 : k0 ∈ V) (p : ℕ)
    (x : Finset (Finset ι) → M) (hx : Supp V p x) (hc : ∀ D, bd V x D = 0)
    (hm : ∀ C, x C ≠ 0 → V.erase k0 ∉ C) :
    ∃ y, Supp V (p + 1) y ∧ ∀ D, bd V y D = x D := by
  let bad : (Finset (Finset ι) → M) → Finset (Finset ι) := fun z =>
    V.powerset.filter fun T => k0 ∉ T ∧ ∃ C, z C ≠ 0 ∧ T ∈ C
  suffices H : ∀ N, ∀ x : Finset (Finset ι) → M, (bad x).card = N → Supp V p x →
      (∀ D, bd V x D = 0) → (∀ C, x C ≠ 0 → V.erase k0 ∉ C) →
      ∃ y, Supp V (p + 1) y ∧ ∀ D, bd V y D = x D from H _ x rfl hx hc hm
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro x hN hx hc hm
    by_cases hne : (bad x).Nonempty
    swap
    · set k : Finset ι := {k0} with hk
      have hkV : k ⊂ V := by
        refine (Finset.singleton_subset_iff.2 hk0).ssubset_of_ne fun h => ?_
        have := congrArg Finset.card h
        rw [Finset.card_singleton] at this
        omega
      have hall : ∀ C, x C ≠ 0 → ∀ T ∈ C, k ⊆ T := by
        intro C hC T hT
        rw [hk, Finset.singleton_subset_iff]
        by_contra h
        exact hne ⟨T, Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 ((hx C hC).1.1 T hT).2.subset, h, C, hC, hT⟩⟩
      refine ⟨hop k x, hop_supp hkV (by rw [hk]; exact Finset.singleton_nonempty _) hx
        (fun C hC T hT => Or.inr (hall C hC T hT)), fun D => ?_⟩
      have h1 := bd_hop V k hkV.subset x D (fun _ T hT _ =>
        Or.inr (hall _ hT T (Finset.mem_insert_self _ _)))
      have h2 : hop k (bd V x) D = 0 := by
        unfold hop
        split
        · rw [hc, smul_zero]
        · rfl
      rwa [h2, add_zero] at h1
    · obtain ⟨b, hb, hmax⟩ := Finset.exists_max_image (bad x) Finset.card hne
      obtain ⟨_, hk0b, C0, hC0, hbC0⟩ := Finset.mem_filter.1 hb
      have hbch := (hx C0 hC0).1.1 b hbC0
      have hbne : b ≠ V.erase k0 := fun h => hm C0 hC0 (h ▸ hbC0)
      set k : Finset ι := insert k0 b with hk
      have hkV : k ⊂ V := by
        refine (Finset.insert_subset hk0 hbch.2.subset).ssubset_of_ne fun h => ?_
        exact hbne (by rw [← h, Finset.erase_insert hk0b])
      have hkne : k.Nonempty := ⟨k0, Finset.mem_insert_self _ _⟩
      have hbk : b ≠ k := fun h => hk0b (h ▸ Finset.mem_insert_self _ _)
      set xb : Finset (Finset ι) → M := fun C => if b ∈ C then x C else 0 with hxbdef
      have hxb : ∀ C, xb C ≠ 0 → b ∈ C ∧ x C ≠ 0 := by
        intro C h
        simp only [hxbdef] at h
        split at h
        · exact ⟨‹_›, h⟩
        · exact absurd rfl h
      have hcmp : ∀ C, x C ≠ 0 → b ∈ C → ∀ T ∈ C, T ⊆ k ∨ k ⊆ T := by
        intro C hC hbC T hT
        rcases (hx C hC).1.2 T hT b hbC with h | h
        · exact Or.inl (h.trans (Finset.subset_insert _ _))
        by_cases hk0T : k0 ∈ T
        · exact Or.inr (Finset.insert_subset hk0T h)
        · have hTbad : T ∈ bad x := Finset.mem_filter.2
            ⟨Finset.mem_powerset.2 ((hx C hC).1.1 T hT).2.subset, hk0T, C, hC, hT⟩
          have : b = T := Finset.eq_of_subset_of_card_le h (hmax T hTbad)
          exact Or.inl (this ▸ Finset.subset_insert _ _)
      have hxbS : Supp V p xb := fun C h => hx C (hxb C h).2
      have hy : Supp V (p + 1) (hop k xb) :=
        hop_supp hkV hkne hxbS fun C h => hcmp C (hxb C h).2 (hxb C h).1
      have hbdy : ∀ D, b ∈ D → bd V (hop k xb) D = x D := by
        intro D hbD
        have h1 := bd_hop V k hkV.subset xb D (fun _ T hT _ => by
          obtain ⟨hbC, hC⟩ := hxb _ hT
          exact hcmp _ hC hbC T (Finset.mem_insert_self _ _))
        have h2 : hop k (bd V xb) D = 0 := by
          unfold hop
          split
          swap
          · rfl
          have hbD' : b ∈ D.erase k := Finset.mem_erase.2 ⟨hbk, hbD⟩
          have : bd V xb (D.erase k) = bd V x (D.erase k) := by
            refine Finset.sum_congr rfl fun T _ => ?_
            simp only [hxbdef, if_pos (Finset.mem_insert_of_mem hbD')]
          rw [this, hc, smul_zero]
        rw [h2, add_zero] at h1
        rw [h1]
        exact if_pos hbD
      set x' := x - bd V (hop k xb) with hx'def
      have hx'0 : ∀ C, b ∈ C → x' C = 0 := fun C h => sub_eq_zero.2 (hbdy C h).symm
      have hbs : Supp V p (bd V (hop k xb)) := bd_supp hy
      have hx' : Supp V p x' := by
        intro C h
        by_cases h1 : x C = 0
        · exact hbs C (fun h2 => h (by simp [hx'def, h1, h2]))
        · exact hx C h1
      have hc' : ∀ D, bd V x' D = 0 := by
        intro D
        rw [hx'def, bd_sub, hc, bd_bd hy, sub_zero]
      have hsup : ∀ C, x' C ≠ 0 → ∀ T ∈ C, k0 ∉ T → ∃ C', x C' ≠ 0 ∧ T ∈ C' := by
        intro C h T hT hk0T
        by_cases h1 : x C = 0
        swap
        · exact ⟨C, h1, hT⟩
        have h2 : bd V (hop k xb) C ≠ 0 := fun h2 => h (by simp [hx'def, h1, h2])
        obtain ⟨U, _, h3⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
        have h4 : hop k xb (insert U C) ≠ 0 := fun h0 => h3 (by rw [h0, smul_zero])
        unfold hop at h4
        split at h4
        swap
        · exact absurd rfl h4
        have h5 : xb ((insert U C).erase k) ≠ 0 := fun h0 => h4 (by rw [h0, smul_zero])
        refine ⟨_, (hxb _ h5).2, Finset.mem_erase.2
          ⟨fun h => hk0T (h ▸ Finset.mem_insert_self _ _), Finset.mem_insert_of_mem hT⟩⟩
      have hm' : ∀ C, x' C ≠ 0 → V.erase k0 ∉ C := by
        intro C h hmem
        obtain ⟨C', hC', hmC'⟩ := hsup C h _ hmem (Finset.not_mem_erase _ _)
        exact hm C' hC' hmC'
      have hlt : (bad x').card < N := by
        have hsub : bad x' ⊆ (bad x).erase b := by
          intro T hT
          obtain ⟨hTV, hk0T, C, hC, hTC⟩ := Finset.mem_filter.1 hT
          exact Finset.mem_erase.2 ⟨fun h => hC (hx'0 C (h ▸ hTC)),
            Finset.mem_filter.2 ⟨hTV, hk0T, hsup C hC T hTC hk0T⟩⟩
        have h1 := Finset.card_le_card hsub
        have h2 := Finset.card_erase_add_one hb
        omega
      obtain ⟨y', hy', hbd'⟩ := ih _ hlt x' rfl hx' hc' hm'
      refine ⟨hop k xb + y', hy.add hy', fun D => ?_⟩
      rw [bd_add, hbd', hx'def]
      simp

/-- **Exactness of the chains of proper nonempty subsets.** -/
theorem exactness (n : ℕ) : ∀ (V : Finset ι), V.card = n + 1 → Diamond s V →
    ∀ (p : ℕ) (x : Finset (Finset ι) → M), Supp V p x → (∀ D, bd V x D = 0) →
    (p = n → ∃ c : M, ∀ C, x C = zc s n V C • c) ∧
    (p < n → ∃ y, Supp V (p + 1) y ∧ ∀ D, bd V y D = x D) := by
  induction n with
  | zero =>
    intro V _ _ p x hx _
    refine ⟨fun hp => ?_, fun h => absurd h (Nat.not_lt_zero p)⟩
    subst hp
    refine ⟨(s ∅ V : ℤ) • x ∅, fun C => ?_⟩
    simp only [zc]
    split
    · next h =>
      subst h
      rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    · next h =>
      rw [zero_smul]
      by_contra hne
      exact h (Finset.card_eq_zero.1 (hx C hne).2)
  | succ n ih =>
    intro V hV hd p x hx hc
    obtain ⟨k0, hk0⟩ : V.Nonempty := Finset.card_pos.1 (by omega)
    have hmc : (V.erase k0).card = n + 1 := by
      rw [Finset.card_erase_of_mem hk0, hV]
      rfl
    have hmV : V.erase k0 ⊂ V := Finset.erase_ssubset hk0
    have hdm : Diamond s (V.erase k0) := fun A B h1 h2 h3 => hd A B h1 (h2.trans hmV.subset) h3
    cases p with
    | zero =>
      refine ⟨fun h => absurd h (Nat.succ_ne_zero n).symm, fun _ => ?_⟩
      refine cone_exact V n hV hk0 0 x hx hc fun C hC h => ?_
      rw [Finset.card_eq_zero.1 (hx C hC).2] at h
      exact Finset.not_mem_empty _ h
    | succ q =>
      set m := V.erase k0 with hmdef
      have hwith : ∀ C, x C ≠ 0 → m ∈ C → ∀ T ∈ C, T ≠ m → T ⊂ m := by
        intro C hC hmC T hT hTm
        have hch := (hx C hC).1
        rcases hch.2 T hT m hmC with h | h
        · exact h.ssubset_of_ne hTm
        · have h3 := Finset.card_lt_card (hch.1 T hT).2
          exact absurd (Finset.eq_of_subset_of_card_le h (by omega)).symm hTm
      let res : Finset (Finset ι) → M := fun D =>
        if ∀ T ∈ D, T ⊂ m then x (insert m D) else 0
      have hres : Supp m q res := by
        intro D h
        simp only [res] at h
        split at h
        swap
        · exact absurd rfl h
        next hD =>
        obtain ⟨h1, h2⟩ := hx _ h
        have hmD : m ∉ D := fun h => (hD m h).ne rfl
        rw [Finset.card_insert_of_not_mem hmD] at h2
        exact ⟨⟨fun T hT => ⟨(h1.1 T (Finset.mem_insert_of_mem hT)).1, hD T hT⟩,
          fun A hA B hB => h1.2 A (Finset.mem_insert_of_mem hA) B (Finset.mem_insert_of_mem hB)⟩,
          by omega⟩
      have hres_c : ∀ D, bd m res D = 0 := by
        intro D
        by_cases hD : ∀ T ∈ D, T ⊂ m
        swap
        · refine Finset.sum_eq_zero fun T _ => ?_
          have : res (insert T D) = 0 :=
            if_neg (fun h => hD fun U hU => h U (Finset.mem_insert_of_mem hU))
          rw [this, smul_zero]
        have hmD : m ∉ D := fun h => (hD m h).ne rfl
        have key : bd m res D = bd V x (insert m D) := by
          refine sum_eq_sum_of ?_ ?_ ?_
          · intro T hT hnot
            obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hT
            rw [Finset.mem_powerset] at h1
            have hTm : T = m := by
              by_contra h
              exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 (h1.trans hmV.subset),
                by simp [h, h2]⟩)
            have : res (insert T D) = 0 :=
              if_neg (fun h => (h T (Finset.mem_insert_self _ _)).ne hTm)
            rw [this, smul_zero]
          · intro T hT hnot
            obtain ⟨_, h2⟩ := Finset.mem_sdiff.1 hT
            rw [Finset.mem_insert, not_or] at h2
            have : x (insert T (insert m D)) = 0 := by
              by_contra hne
              have := hwith _ hne (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) T
                (Finset.mem_insert_self _ _) h2.1
              exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 this.subset, h2.2⟩)
            rw [this, smul_zero]
          · intro T hT hT'
            obtain ⟨h1, _⟩ := Finset.mem_sdiff.1 hT
            rw [Finset.mem_powerset] at h1
            have h3 := (Finset.mem_sdiff.1 hT').2
            rw [Finset.mem_insert, not_or] at h3
            have hTm : T ⊂ m := h1.ssubset_of_ne h3.1
            have hr : res (insert T D) = x (insert m (insert T D)) := by
              refine if_pos fun U hU => ?_
              rcases Finset.mem_insert.1 hU with rfl | hU
              · exact hTm
              · exact hD U hU
            have hp : pos (insert T (insert m D)) T = pos (insert T D) T := by
              rw [ins_comm, pos_insert _ _ _ (by simp [Ne.symm h3.1, hmD]),
                if_neg hTm.not_subset, add_zero]
            rw [hr, hp, ins_comm T m]
        rw [key, hc]
      obtain ⟨ih1, ih2⟩ := ih m hmc hdm q res hres hres_c
      refine ⟨fun hp => ?_, fun hp => ?_⟩
      · have hq : q = n := by omega
        obtain ⟨c, hc'⟩ := ih1 hq
        refine ⟨(s m V : ℤ) • c, fun C => ?_⟩
        set c' := (s m V : ℤ) • c with hcdef
        set x' := x - fun C => zc s (n + 1) V C • c' with hx'def
        have hx' : Supp V (n + 1) x' := by
          intro C h
          by_cases h1 : x C = 0
          · have h2 : zc s (n + 1) V C ≠ 0 := fun h2 => h (by simp [hx'def, h1, h2])
            exact zc_supp s (n + 1) V hV C h2
          · have := hx C h1
            exact ⟨this.1, by omega⟩
        have hxc' : ∀ D, bd V x' D = 0 := by
          intro D
          rw [hx'def, bd_sub, hc, bd_smul, bd_zc s (n + 1) V hV hd, zero_smul, sub_zero]
        have hx'm : ∀ C, x' C ≠ 0 → V.erase k0 ∉ C := by
          rw [← hmdef]
          intro C h hmC
          apply h
          show x C - zc s (n + 1) V C • c' = 0
          have htop := zc_top s n V hV hk0 C (hmdef ▸ hmC)
          rw [← hmdef] at htop
          rw [sub_eq_zero, htop]
          by_cases hD : ∀ T ∈ C.erase m, T ⊂ m
          · have h1 : x C = res (C.erase m) := by
              simp only [res, if_pos hD, Finset.insert_erase hmC]
            have hs : (s m V : ℤ) * (s m V : ℤ) = 1 := by
              rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
            rw [h1, hc' (C.erase m), hcdef, smul_smul]
            congr 1
            linear_combination -(zc s n m (C.erase m)) * hs
          · have h1 : x C = 0 := by
              by_contra hne
              exact hD fun T hT => hwith C hne hmC T (Finset.mem_erase.1 hT).2
                (Finset.mem_erase.1 hT).1
            have h2 : zc s n m (C.erase m) = 0 := by
              by_contra hne
              exact hD fun T hT => ((zc_supp s n m hmc _ hne).1.1 T hT).2
            rw [h1, h2, mul_zero, zero_smul]
        obtain ⟨y, hy, hbd⟩ := cone_exact V n hV hk0 (n + 1) x' hx' hxc' hx'm
        have hy0 : y = 0 := by
          funext D
          by_contra h
          obtain ⟨h1, h2⟩ := hy D h
          have := h1.card_le hV
          omega
        have h1 := hbd C
        have h0 : bd V (0 : Finset (Finset ι) → M) C = 0 := by simp [bd]
        rw [hy0, h0] at h1
        exact sub_eq_zero.1 h1.symm
      · obtain ⟨y', hy', hbd'⟩ := ih2 (by omega)
        let y : Finset (Finset ι) → M := fun D => if m ∈ D then y' (D.erase m) else 0
        have hy : Supp V (q + 1 + 1) y := by
          intro D h
          simp only [y] at h
          split at h
          swap
          · exact absurd rfl h
          next hmD =>
          obtain ⟨h1, h2⟩ := hy' _ h
          refine ⟨⟨fun T hT => ?_, fun A hA B hB => ?_⟩, ?_⟩
          · by_cases hTm : T = m
            · subst hTm
              exact ⟨Finset.card_pos.1 (by omega), hmV⟩
            · have := h1.1 T (Finset.mem_erase.2 ⟨hTm, hT⟩)
              exact ⟨this.1, this.2.trans hmV⟩
          · by_cases hAm : A = m
            · by_cases hBm : B = m
              · exact Or.inl (by rw [hAm, hBm])
              · refine Or.inr ?_
                rw [hAm]
                exact (h1.1 B (Finset.mem_erase.2 ⟨hBm, hB⟩)).2.subset
            · by_cases hBm : B = m
              · refine Or.inl ?_
                rw [hBm]
                exact (h1.1 A (Finset.mem_erase.2 ⟨hAm, hA⟩)).2.subset
              · exact h1.2 A (Finset.mem_erase.2 ⟨hAm, hA⟩) B (Finset.mem_erase.2 ⟨hBm, hB⟩)
          · rw [← Finset.card_erase_add_one hmD, h2]
        have hbdy : ∀ D, m ∈ D → bd V y D = x D := by
          intro D hmD
          have key : bd V y D = bd m y' (D.erase m) := by
            refine sum_eq_sum_of ?_ ?_ ?_
            · intro T hT hnot
              obtain ⟨_, h2⟩ := Finset.mem_sdiff.1 hT
              have hTm : T ≠ m := fun h => h2 (h ▸ hmD)
              have : y (insert T D) = 0 := by
                simp only [y, if_pos (Finset.mem_insert_of_mem hmD),
                  Finset.erase_insert_of_ne hTm]
                by_contra hne
                have := ((hy' _ hne).1.1 T (Finset.mem_insert_self _ _)).2
                exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 this.subset,
                  fun h => h2 (Finset.mem_erase.1 h).2⟩)
              rw [this, smul_zero]
            · intro T hT hnot
              obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hT
              rw [Finset.mem_powerset] at h1
              have hTm : T = m := by
                by_contra h
                exact hnot (Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 (h1.trans hmV.subset),
                  fun h' => h2 (Finset.mem_erase.2 ⟨h, h'⟩)⟩)
              have : y' (insert T (D.erase m)) = 0 := by
                by_contra hne
                exact ((hy' _ hne).1.1 T (Finset.mem_insert_self _ _)).2.ne hTm
              rw [this, smul_zero]
            · intro T hT hT'
              obtain ⟨_, h2⟩ := Finset.mem_sdiff.1 hT
              have h3 := (Finset.mem_sdiff.1 hT').1
              rw [Finset.mem_powerset] at h3
              have hTm : T ≠ m := fun h => h2 (h ▸ hmD)
              have hTsub : T ⊂ m := h3.ssubset_of_ne hTm
              have hr : y (insert T D) = y' (insert T (D.erase m)) := by
                simp only [y, if_pos (Finset.mem_insert_of_mem hmD),
                  Finset.erase_insert_of_ne hTm]
              have hp : pos (insert T D) T = pos (insert T (D.erase m)) T := by
                have : insert T D = insert m (insert T (D.erase m)) := by
                  rw [ins_comm, Finset.insert_erase hmD]
                rw [this, pos_insert _ _ _ (by simp [hTm.symm]), if_neg hTsub.not_subset, add_zero]
              rw [hr, hp]
          rw [key, hbd']
          simp only [res, Finset.insert_erase hmD]
          split
          · rfl
          next h =>
          by_contra hne
          exact h fun T hT => hwith D (Ne.symm hne) hmD T (Finset.mem_erase.1 hT).2
            (Finset.mem_erase.1 hT).1
        set x' := x - bd V y with hx'def
        have hbs : Supp V (q + 1) (bd V y) := bd_supp hy
        have hx' : Supp V (q + 1) x' := by
          intro C h
          by_cases h1 : x C = 0
          · exact hbs C (fun h2 => h (by simp [hx'def, h1, h2]))
          · exact hx C h1
        have hc' : ∀ D, bd V x' D = 0 := by
          intro D
          rw [hx'def, bd_sub, hc, bd_bd hy, sub_zero]
        have hm' : ∀ C, x' C ≠ 0 → V.erase k0 ∉ C := by
          rw [← hmdef]
          intro C h hmC
          exact h (sub_eq_zero.2 (hbdy C hmC).symm)
        obtain ⟨y'', hy'', hbd''⟩ := cone_exact V n hV hk0 (q + 1) x' hx' hc' hm'
        refine ⟨y + y'', hy.add hy'', fun D => ?_⟩
        rw [bd_add, hbd'', hx'def]
        simp

end Cube

/-! ## 2. Boolean strata and flags -/

section Strata

variable {S : Type} [PartialOrder S] [Fintype S] (B : BoolStrata S)
variable {M : Type} [AddCommGroup M]

noncomputable local instance barFintype (p : ℕ) : Fintype (BarFlag S p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag S p => (σ : Fin (p + 1) → S))
    DFunLike.coe_injective)

/-- The identification of the strata above `a` with the proper subsets. -/
def eqv (a : S) : Set.Ici a ≃o {T : Finset (Fin (B.rank a + 1)) // T ≠ Finset.univ} :=
  Classical.choose (B.boolean a)

lemma eqv_card (a : S) (c : Set.Ici a) : B.rank c.1 + (eqv B a c).1.card = B.rank a :=
  Classical.choose_spec (B.boolean a) c

/-- The proper subset of a stratum `c ≥ a`. -/
def Ec (a c : S) : Finset (Fin (B.rank a + 1)) :=
  if h : a ≤ c then (eqv B a ⟨c, h⟩).1 else ∅

lemma Ec_eq {a c : S} (h : a ≤ c) : Ec B a c = (eqv B a ⟨c, h⟩).1 := dif_pos h

lemma Ec_card {a c : S} (h : a ≤ c) : B.rank c + (Ec B a c).card = B.rank a := by
  rw [Ec_eq B h]
  exact eqv_card B a ⟨c, h⟩

lemma Ec_ne_univ {a c : S} (h : a ≤ c) : Ec B a c ≠ Finset.univ := by
  rw [Ec_eq B h]
  exact (eqv B a ⟨c, h⟩).2

lemma Ec_le {a c d : S} (hc : a ≤ c) (hd : a ≤ d) : Ec B a c ⊆ Ec B a d ↔ c ≤ d := by
  rw [Ec_eq B hc, Ec_eq B hd]
  exact (eqv B a).le_iff_le (x := ⟨c, hc⟩) (y := ⟨d, hd⟩)

lemma Ec_inj {a c d : S} (hc : a ≤ c) (hd : a ≤ d) (h : Ec B a c = Ec B a d) : c = d :=
  le_antisymm ((Ec_le B hc hd).1 (le_of_eq h)) ((Ec_le B hd hc).1 (le_of_eq h.symm))

lemma Ec_lt {a c d : S} (hc : a ≤ c) (h : c < d) : Ec B a c ⊂ Ec B a d :=
  ((Ec_le B hc (hc.trans h.le)).2 h.le).ssubset_of_ne fun e =>
    h.ne (Ec_inj B hc (hc.trans h.le) e)

lemma lt_of_Ec {a c d : S} (hc : a ≤ c) (hd : a ≤ d) (h : Ec B a c ⊂ Ec B a d) : c < d :=
  ((Ec_le B hc hd).1 h.subset).lt_of_ne fun e => h.ne (by rw [e])

lemma Ec_self (a : S) : Ec B a a = ∅ := by
  have := Ec_card B (le_refl a)
  exact Finset.card_eq_zero.1 (by omega)

lemma rank_lt {a c : S} (h : a < c) : B.rank c < B.rank a := by
  have := Finset.card_lt_card (Ec_lt B (le_refl a) h)
  have := Ec_card B h.le
  omega

lemma Ec_surj (a : S) {T : Finset (Fin (B.rank a + 1))} (hT : T ≠ Finset.univ) :
    ∃ c, a ≤ c ∧ Ec B a c = T := by
  refine ⟨((eqv B a).symm ⟨T, hT⟩).1, ((eqv B a).symm ⟨T, hT⟩).2, ?_⟩
  have h : a ≤ ((eqv B a).symm ⟨T, hT⟩).1 := ((eqv B a).symm ⟨T, hT⟩).2
  rw [Ec_eq B h, Subtype.coe_eta, OrderIso.apply_symm_apply]

/-- The chain of subsets of a flag. -/
def code (a : S) {p : ℕ} (σ : BarFlag S p) : Finset (Finset (Fin (B.rank a + 1))) :=
  Finset.univ.image fun i : Fin p => Ec B a (σ i.succ)

omit [Fintype S] in
lemma le_flag {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) (i : Fin (p + 1)) : a ≤ σ i :=
  h0 ▸ σ.monotone (Fin.zero_le i)

lemma E_strict {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) {i j : Fin (p + 1)}
    (h : i < j) : Ec B a (σ i) ⊂ Ec B a (σ j) :=
  Ec_lt B (le_flag h0 i) (σ.strictMono h)

lemma E_succ_inj {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) :
    Function.Injective (fun i : Fin p => Ec B a (σ i.succ)) := fun _ _ h =>
  Fin.succ_injective _ (σ.injective (Ec_inj B (le_flag h0 _) (le_flag h0 _) h))

lemma code_card {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) : (code B a σ).card = p := by
  rw [code, Finset.card_image_of_injective _ (E_succ_inj B h0), Finset.card_univ,
    Fintype.card_fin]

lemma code_isCh {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) :
    IsCh Finset.univ (code B a σ) := by
  refine ⟨fun T hT => ?_, fun A hA A' hA' => ?_⟩
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hT
    refine ⟨?_, Finset.ssubset_univ_iff.2 (Ec_ne_univ B (le_flag h0 _))⟩
    have := E_strict B h0 (Fin.succ_pos i)
    rw [h0, Ec_self] at this
    exact Finset.nonempty_iff_ne_empty.2 this.ne'
  · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hA
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hA'
    rcases le_total i j with h | h
    · exact Or.inl ((Ec_le B (le_flag h0 _) (le_flag h0 _)).2
        (σ.monotone (Fin.succ_le_succ_iff.2 h)))
    · exact Or.inr ((Ec_le B (le_flag h0 _) (le_flag h0 _)).2
        (σ.monotone (Fin.succ_le_succ_iff.2 h)))

lemma code_pos {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) (i : Fin p) :
    pos (code B a σ) (Ec B a (σ i.succ)) = i.val + 1 := by
  unfold pos code
  rw [Finset.filter_image, Finset.card_image_of_injective _ (E_succ_inj B h0)]
  have : (Finset.univ.filter fun j : Fin p => Ec B a (σ j.succ) ⊆ Ec B a (σ i.succ)) =
      Finset.Iic i := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
    rw [Ec_le B (le_flag h0 _) (le_flag h0 _), σ.le_iff_le, Fin.succ_le_succ_iff]
  rw [this, Fin.card_Iic]

lemma code_inj {a : S} {p : ℕ} {σ τ : BarFlag S p} (h0 : σ 0 = a) (h0' : τ 0 = a)
    (h : code B a σ = code B a τ) : σ = τ := by
  refine DFunLike.ext _ _ fun i => ?_
  induction i using Fin.cases with
  | zero => rw [h0, h0']
  | succ i =>
    have hm : Ec B a (σ i.succ) ∈ code B a τ := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hm
    have e1 := code_pos B h0 i
    rw [h, ← hj, code_pos B h0' j] at e1
    have : j = i := Fin.ext (by omega)
    rw [this] at hj
    exact Ec_inj B (le_flag h0 _) (le_flag h0' _) hj.symm

lemma code_surj (a : S) (p : ℕ) : ∀ C, IsCh Finset.univ C → C.card = p →
    ∃ σ : BarFlag S p, σ 0 = a ∧ code B a σ = C := by
  induction p with
  | zero =>
    intro C _ hC
    refine ⟨OrderEmbedding.ofStrictMono (fun _ : Fin 1 => a) (fun i j h => absurd h (by omega)),
      rfl, ?_⟩
    rw [Finset.card_eq_zero.1 hC]
    simp [code]
  | succ p ih =>
    intro C hC hcard
    obtain ⟨T, hT, hmax⟩ := Finset.exists_max_image C Finset.card (Finset.card_pos.1 (by omega))
    obtain ⟨σ, h0, hσ⟩ := ih (C.erase T) (hC.subset (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hT, hcard]; rfl)
    obtain ⟨c, hac, hc⟩ := Ec_surj B a (Finset.ssubset_univ_iff.1 (hC.1 T hT).2)
    have hlast : σ (Fin.last p) < c := by
      refine lt_of_Ec B (le_flag h0 _) hac ?_
      rw [hc]
      cases p with
      | zero =>
        have : σ (Fin.last 0) = a := h0
        rw [this, Ec_self]
        exact Finset.empty_ssubset.2 (hC.1 T hT).1
      | succ q =>
        have hm : Ec B a (σ (Fin.last (q + 1))) ∈ C.erase T := by
          rw [← hσ]
          exact Finset.mem_image.2 ⟨Fin.last q, Finset.mem_univ _, by rw [Fin.succ_last]⟩
        obtain ⟨hne, hm'⟩ := Finset.mem_erase.1 hm
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, hne⟩
        rcases hC.2 _ hm' T hT with h | h
        · exact h
        · exact (Finset.eq_of_subset_of_card_le h (hmax _ hm')).ge
    have hmono : StrictMono (Fin.snoc (α := fun _ => S) (fun i => σ i) c) := by
      refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
      induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
        exact hlast
      | cast j =>
        rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact σ.strictMono (Fin.castSucc_lt_succ j)
    refine ⟨OrderEmbedding.ofStrictMono _ hmono, ?_, ?_⟩
    · show Fin.snoc (α := fun _ => S) (fun i => σ i) c (0 : Fin (p + 2)) = a
      rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact h0
    · have : code B a (OrderEmbedding.ofStrictMono _ hmono) = insert T (code B a σ) := by
        ext U
        simp only [code, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          OrderEmbedding.coe_ofStrictMono]
        rw [Fin.exists_fin_succ']
        simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hc]
        rw [or_comm, eq_comm]
      rw [this, hσ, Finset.insert_erase hT]

omit [Fintype S] in
lemma face_zero {p : ℕ} (σ : BarFlag S (p + 1)) {i : Fin (p + 2)} (hi : i ≠ 0) :
    flagFace σ i 0 = σ 0 := by
  show σ (i.succAbove 0) = σ 0
  rw [Fin.succAbove_ne_zero_zero hi]

lemma code_face {a : S} {p : ℕ} (σ : BarFlag S (p + 1)) (h0 : σ 0 = a) (j : Fin (p + 1)) :
    code B a (flagFace σ j.succ) = (code B a σ).erase (Ec B a (σ j.succ)) := by
  have h1 : code B a (flagFace σ j.succ) =
      (Finset.univ.image j.succAbove).image (fun i => Ec B a (σ i.succ)) := by
    rw [code, Finset.image_image]
    refine Finset.image_congr fun k _ => ?_
    show Ec B a (σ (j.succ.succAbove k.succ)) = Ec B a (σ (j.succAbove k).succ)
    rw [Fin.succ_succAbove_succ]
  rw [h1, Fin.image_succAbove_univ, Finset.compl_singleton,
    Finset.image_erase (E_succ_inj B h0)]
  rfl

/-- Transport a function on flags to chains of subsets. -/
def xf (a : S) {p : ℕ} (x : BarFlag S p → M) (C : Finset (Finset (Fin (B.rank a + 1)))) : M :=
  ∑ σ : BarFlag S p, if σ 0 = a ∧ code B a σ = C then x σ else 0

lemma xf_code {a : S} {p : ℕ} (x : BarFlag S p → M) {σ : BarFlag S p} (h0 : σ 0 = a) :
    xf B a x (code B a σ) = x σ := by
  rw [xf, Finset.sum_eq_single σ, if_pos ⟨h0, rfl⟩]
  · intro τ _ hτ
    exact if_neg fun h => hτ (code_inj B h.1 h0 h.2)
  · exact fun h => absurd (Finset.mem_univ σ) h

lemma xf_ne {a : S} {p : ℕ} {x : BarFlag S p → M} {C} (h : xf B a x C ≠ 0) :
    ∃ σ : BarFlag S p, σ 0 = a ∧ code B a σ = C := by
  obtain ⟨σ, _, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  split at h
  · exact ⟨σ, ‹_›⟩
  · exact absurd rfl h

lemma xf_supp (a : S) {p : ℕ} (x : BarFlag S p → M) : Supp Finset.univ p (xf B a x) := by
  intro C h
  obtain ⟨σ, h0, rfl⟩ := xf_ne B h
  exact ⟨code_isCh B h0, code_card B h0⟩

/-- The signs transported to the cube. -/
def sgn (a : S) (A A' : Finset (Fin (B.rank a + 1))) : ℤˣ :=
  if h : A ≠ Finset.univ then
    if h' : A' ≠ Finset.univ then B.ε ((eqv B a).symm ⟨A, h⟩).1 ((eqv B a).symm ⟨A', h'⟩).1
    else B.εTop ((eqv B a).symm ⟨A, h⟩).1
  else 1

lemma symm_Ec {a c : S} (h : a ≤ c) :
    ((eqv B a).symm ⟨Ec B a c, Ec_ne_univ B h⟩).1 = c := by
  have : (⟨Ec B a c, Ec_ne_univ B h⟩ : {T : Finset (Fin (B.rank a + 1)) // T ≠ Finset.univ}) =
      eqv B a ⟨c, h⟩ := Subtype.ext (Ec_eq B h)
  rw [this, OrderIso.symm_apply_apply]

lemma sgn_E {a c d : S} (hc : a ≤ c) (hd : a ≤ d) :
    sgn B a (Ec B a c) (Ec B a d) = B.ε c d := by
  unfold sgn
  rw [dif_pos (Ec_ne_univ B hc), dif_pos (Ec_ne_univ B hd), symm_Ec B hc, symm_Ec B hd]

lemma sgn_top {a c : S} (hc : a ≤ c) : sgn B a (Ec B a c) Finset.univ = B.εTop c := by
  unfold sgn
  rw [dif_pos (Ec_ne_univ B hc), dif_neg (by simp), symm_Ec B hc]

lemma Ec_insert {a α : S} (haα : a ≤ α) {v : Fin (B.rank a + 1)} (hv : v ∉ Ec B a α)
    (h2 : (Ec B a α).card + 2 ≤ B.rank a + 1) :
    ∃ m, a ≤ m ∧ α < m ∧ Ec B a m = insert v (Ec B a α) := by
  have : insert v (Ec B a α) ≠ Finset.univ := by
    intro h
    have := congrArg Finset.card h
    rw [Finset.card_insert_of_not_mem hv, Finset.card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨m, ham, hm⟩ := Ec_surj B a this
  refine ⟨m, ham, lt_of_Ec B haα ham ?_, hm⟩
  rw [hm]
  exact Finset.ssubset_insert hv

lemma diamond_sgn (a : S) : Diamond (sgn B a) Finset.univ := by
  intro A A' hAA _ hcard
  have hA : A ≠ Finset.univ := by
    rintro rfl
    have := Finset.card_le_univ A'
    rw [Finset.card_univ] at hcard
    omega
  obtain ⟨α, haα, rfl⟩ := Ec_surj B a hA
  have hcα := Ec_card B haα
  have h2 : (Ec B a α).card + 2 ≤ B.rank a + 1 := by
    have := Finset.card_le_univ A'
    rw [Fintype.card_fin] at this
    omega
  have hex : ∀ v ∈ A' \ Ec B a α, ∃ m, a ≤ m ∧ α < m ∧ Ec B a m = insert v (Ec B a α) :=
    fun v hv => Ec_insert B haα (Finset.mem_sdiff.1 hv).2 h2
  have : Nonempty S := ⟨a⟩
  choose! g hg1 hg2 hg3 using hex
  have hinj : ∀ v ∈ A' \ Ec B a α, ∀ w ∈ A' \ Ec B a α, g v = g w → v = w := by
    intro v hv w hw h
    have e : insert v (Ec B a α) = insert w (Ec B a α) := by
      rw [← hg3 v hv, ← hg3 w hw, h]
    have : v ∈ insert w (Ec B a α) := e ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.1 this with h | h
    · exact h
    · exact absurd h (Finset.mem_sdiff.1 hv).2
  have hsurj : ∀ m, α < m → (Ec B a m).card = (Ec B a α).card + 1 → Ec B a m ⊆ A' →
      ∃ v, ∃ hv : v ∈ A' \ Ec B a α, g v = m := by
    intro m hm hmc hsub
    have ham : a ≤ m := haα.trans hm.le
    have hss := Ec_lt B haα hm
    have : (Ec B a m \ Ec B a α).card = 1 := by
      rw [Finset.card_sdiff hss.subset]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 this
    have hvm := Finset.mem_sdiff.1 (show v ∈ Ec B a m \ Ec B a α by rw [hv]; simp)
    have hv' : v ∈ A' \ Ec B a α := Finset.mem_sdiff.2 ⟨hsub hvm.1, hvm.2⟩
    refine ⟨v, hv', Ec_inj B (hg1 v hv') ham ?_⟩
    rw [hg3 v hv', Finset.insert_eq, ← hv, Finset.sdiff_union_of_subset hss.subset]
  by_cases hA' : A' = Finset.univ
  · have hr : B.rank α = 1 := by
      rw [hA', Finset.card_univ, Fintype.card_fin] at hcard
      omega
    have key := B.diamondTop α hr
    rw [← Finset.sum_filter] at key
    rw [← key]
    refine Finset.sum_bij (fun v hv => g v) (fun v hv => ?_) (fun v hv w hw h => hinj v hv w hw h)
      (fun m hm => ?_) (fun v hv => ?_)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hg2 v hv⟩
    · have hm' : α < m := (Finset.mem_filter.1 hm).2
      have := rank_lt B hm'
      have := Ec_card B (haα.trans hm'.le)
      exact hsurj m hm' (by omega) (by rw [hA']; exact Finset.subset_univ _)
    · have e2 : sgn B a (Ec B a (g v)) A' = B.εTop (g v) := by
        rw [hA']
        exact sgn_top B (hg1 v hv)
      rw [← hg3 v hv, sgn_E B haα (hg1 v hv), e2, Units.val_mul]
  · obtain ⟨β, haβ, hβ⟩ := Ec_surj B a hA'
    have hcβ := Ec_card B haβ
    have hαβ : α < β := by
      refine lt_of_Ec B haα haβ ?_
      rw [hβ]
      refine hAA.ssubset_of_ne fun h => ?_
      rw [← h] at hcard
      omega
    have hr : B.rank α = B.rank β + 2 := by
      rw [← hβ] at hcard
      omega
    have key := B.diamond α β hαβ hr
    rw [← Finset.sum_filter] at key
    rw [← key]
    refine Finset.sum_bij (fun v hv => g v) (fun v hv => ?_) (fun v hv w hw h => hinj v hv w hw h)
      (fun m hm => ?_) (fun v hv => ?_)
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hg2 v hv,
        lt_of_Ec B (hg1 v hv) haβ ?_⟩
      rw [hg3 v hv, hβ]
      refine (Finset.insert_subset (Finset.mem_sdiff.1 hv).1 hAA).ssubset_of_ne fun h => ?_
      rw [← h, Finset.card_insert_of_not_mem (Finset.mem_sdiff.1 hv).2] at hcard
      omega
    · obtain ⟨_, hm1, hm2⟩ := Finset.mem_filter.1 hm
      have := rank_lt B hm1
      have := rank_lt B hm2
      have := Ec_card B (haα.trans hm1.le)
      refine hsurj m hm1 (by omega) ?_
      rw [← hβ]
      exact (Ec_lt B (haα.trans hm1.le) hm2).subset
    · have e2 : sgn B a (Ec B a (g v)) A' = B.ε (g v) β := by
        rw [← hβ]
        exact sgn_E B (hg1 v hv) haβ
      rw [← hg3 v hv, sgn_E B haα (hg1 v hv), e2, Units.val_mul]

/-! ### The relative boundary on flags -/

/-- Delete one vertex other than the first. -/
def bdS {p : ℕ} (x : BarFlag S (p + 1) → M) (ρ : BarFlag S p) : M :=
  ∑ σ : BarFlag S (p + 1), ∑ i : Fin (p + 2),
    if i ≠ 0 ∧ flagFace σ i = ρ then ((-1 : ℤ) ^ (i : ℕ)) • x σ else 0

lemma bdS_smul {p : ℕ} (f : BarFlag S (p + 1) → ℤ) (v : M) (ρ : BarFlag S p) :
    bdS (fun σ => f σ • v) ρ = bdS f ρ • v := by
  unfold bdS
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [smul_assoc]
  · rw [zero_smul]

lemma bdS_map {N : Type} [AddCommGroup N] (φ : M →+ N) {p : ℕ} (x : BarFlag S (p + 1) → M)
    (ρ : BarFlag S p) : bdS (fun σ => φ (x σ)) ρ = φ (bdS x ρ) := by
  unfold bdS
  rw [map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [map_zsmul]
  · rw [map_zero]

lemma bdS_sub {p : ℕ} (x y : BarFlag S (p + 1) → M) (ρ : BarFlag S p) :
    bdS (fun σ => x σ - y σ) ρ = bdS x ρ - bdS y ρ := by
  unfold bdS
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rw [smul_sub]
  · rw [sub_zero]

lemma bdS_zero {p : ℕ} {x : BarFlag S (p + 1) → M} (h : ∀ σ, x σ = 0) (ρ : BarFlag S p) :
    bdS x ρ = 0 :=
  Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => by rw [h σ, smul_zero, ite_self]

lemma bdS_ne_start {a : S} {p : ℕ} {x : BarFlag S (p + 1) → M}
    (hx : ∀ σ, σ 0 ≠ a → x σ = 0) {ρ : BarFlag S p} (hρ : ρ 0 ≠ a) : bdS x ρ = 0 := by
  refine Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => ?_
  split
  · next h =>
    have : σ 0 ≠ a := fun h0 => hρ (by rw [← h.2, face_zero σ h.1, h0])
    rw [hx σ this, smul_zero]
  · rfl

lemma bdS_eq (a : S) {p : ℕ} (x : BarFlag S (p + 1) → M) (hx : ∀ σ, σ 0 ≠ a → x σ = 0)
    (ρ : BarFlag S p) (hρ : ρ 0 = a) :
    bdS x ρ = bd Finset.univ (xf B a x) (code B a ρ) := by
  have e : bd Finset.univ (xf B a x) (code B a ρ) =
      ∑ σ : BarFlag S (p + 1), ∑ T ∈ Finset.univ.powerset \ code B a ρ,
        ((-1 : ℤ) ^ pos (insert T (code B a ρ)) T) •
          (if σ 0 = a ∧ code B a σ = insert T (code B a ρ) then x σ else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [xf, Finset.smul_sum]
  rw [e]
  refine Finset.sum_congr rfl fun σ _ => ?_
  by_cases h0 : σ 0 = a
  swap
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro T _
      rw [if_neg (fun h => h0 h.1), smul_zero]
    · intro i _
      rw [hx σ h0, smul_zero, ite_self]
  have e1 : ∀ T, (((-1 : ℤ) ^ pos (insert T (code B a ρ)) T) •
      (if σ 0 = a ∧ code B a σ = insert T (code B a ρ) then x σ else 0)) =
      if code B a σ = insert T (code B a ρ) then
        ((-1 : ℤ) ^ pos (insert T (code B a ρ)) T) • x σ else 0 := fun T => by
    rw [smul_ite, smul_zero]
    simp only [h0, true_and]
  rw [Finset.sum_congr rfl fun T _ => e1 T, ← Finset.sum_filter, ← Finset.sum_filter]
  have key : ∀ j : Fin (p + 1), flagFace σ j.succ = ρ →
      code B a ρ = (code B a σ).erase (Ec B a (σ j.succ)) ∧
        Ec B a (σ j.succ) ∈ code B a σ := by
    intro j hf
    refine ⟨?_, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
    rw [← hf]
    exact code_face B σ h0 j
  refine Finset.sum_bij (fun i _ => Ec B a (σ i)) (fun i hi => ?_) (fun i _ k _ h => ?_)
    (fun T hT => ?_) (fun i hi => ?_)
  · obtain ⟨_, hi0, hf⟩ := Finset.mem_filter.1 hi
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    obtain ⟨hc, hm⟩ := key j hf
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2
      ⟨Finset.mem_powerset.2 (Finset.subset_univ _), ?_⟩, ?_⟩
    · rw [hc]
      exact Finset.not_mem_erase _ _
    · rw [hc, Finset.insert_erase hm]
  · exact σ.injective (Ec_inj B (le_flag h0 _) (le_flag h0 _) h)
  · obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hT
    have hTn := (Finset.mem_sdiff.1 hT1).2
    have hm : T ∈ code B a σ := by
      rw [hT2]
      exact Finset.mem_insert_self _ _
    obtain ⟨j, _, hj⟩ := Finset.mem_image.1 hm
    refine ⟨j.succ, Finset.mem_filter.2 ⟨Finset.mem_univ _, Fin.succ_ne_zero _, ?_⟩, hj⟩
    refine code_inj B ((face_zero σ (Fin.succ_ne_zero _)).trans h0) hρ ?_
    rw [code_face B σ h0, hj, hT2, Finset.erase_insert hTn]
  · obtain ⟨_, hi0, hf⟩ := Finset.mem_filter.1 hi
    obtain ⟨j, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
    obtain ⟨hc, hm⟩ := key j hf
    rw [hc, Finset.insert_erase hm, code_pos B h0, Fin.val_succ]

lemma closed_zero (a : S) (x : BarFlag S 0 → M) (D) : bd Finset.univ (xf B a x) D = 0 := by
  refine Finset.sum_eq_zero fun T _ => ?_
  have : xf B a x (insert T D) = 0 := by
    by_contra h
    exact Finset.insert_ne_empty _ _ (Finset.card_eq_zero.1 (xf_supp B a x _ h).2)
  rw [this, smul_zero]

lemma closed_succ (a : S) {p : ℕ} (x : BarFlag S (p + 1) → M) (hx : ∀ σ, σ 0 ≠ a → x σ = 0)
    (hc : ∀ ρ : BarFlag S p, ρ 0 = a → bdS x ρ = 0) (D) : bd Finset.univ (xf B a x) D = 0 := by
  by_cases h : ∃ ρ : BarFlag S p, ρ 0 = a ∧ code B a ρ = D
  · obtain ⟨ρ, hρ, rfl⟩ := h
    rw [← bdS_eq B a x hx ρ hρ, hc ρ hρ]
  · refine Finset.sum_eq_zero fun T hT => ?_
    have : xf B a x (insert T D) = 0 := by
      by_contra h'
      obtain ⟨h1, h2⟩ := xf_supp B a x _ h'
      rw [Finset.card_insert_of_not_mem (Finset.mem_sdiff.1 hT).2] at h2
      exact h (code_surj B a p D (h1.subset (Finset.subset_insert _ _)) (by omega))
    rw [this, smul_zero]

lemma flag_len {a : S} {p : ℕ} {σ : BarFlag S p} (h0 : σ 0 = a) : p ≤ B.rank a := by
  have := (code_isCh B h0).card_le (n := B.rank a) (by simp)
  rwa [code_card B h0] at this

lemma rank_flag {a : S} (σ : BarFlag S (B.rank a)) (h0 : σ 0 = a) (i : Fin (B.rank a + 1)) :
    B.rank (σ i) + i.val = B.rank a := by
  let f : Fin (B.rank a + 1) → ℕ := fun i => (Ec B a (σ i)).card
  have hmono : StrictMono f := fun i j h => Finset.card_lt_card (E_strict B h0 h)
  have lower : ∀ n (h : n < B.rank a + 1), n ≤ f ⟨n, h⟩ := by
    intro n
    induction n with
    | zero => exact fun _ => Nat.zero_le _
    | succ n ih =>
      intro h
      have h1 := ih (by omega)
      have h2 : f ⟨n, by omega⟩ < f ⟨n + 1, h⟩ := hmono (by exact Nat.lt_succ_self n)
      omega
  have upper : ∀ k n (h : n + k = B.rank a), f ⟨n, by omega⟩ + k ≤ f (Fin.last (B.rank a)) := by
    intro k
    induction k with
    | zero =>
      intro n h
      have : (⟨n, by omega⟩ : Fin (B.rank a + 1)) = Fin.last (B.rank a) := by
        apply Fin.ext
        show n = B.rank a
        omega
      rw [this, add_zero]
    | succ k ih =>
      intro n h
      have h1 := ih (n + 1) (by omega)
      have h2 : f ⟨n, by omega⟩ < f ⟨n + 1, by omega⟩ := hmono (by exact Nat.lt_succ_self n)
      omega
  have htop : f (Fin.last (B.rank a)) ≤ B.rank a := by
    have h1 : Ec B a (σ (Fin.last (B.rank a))) ⊂ Finset.univ :=
      Finset.ssubset_univ_iff.2 (Ec_ne_univ B (le_flag h0 _))
    have := Finset.card_lt_card h1
    rw [Finset.card_univ, Fintype.card_fin] at this
    exact Nat.lt_succ_iff.1 this
  have h1 := lower i.val i.isLt
  have h2 := upper (B.rank a - i.val) i.val (by omega)
  have h3 := Ec_card B (le_flag h0 i)
  change i.val ≤ f i at h1
  change f i + (B.rank a - i.val) ≤ _ at h2
  change B.rank (σ i) + f i = B.rank a at h3
  have := i.isLt
  omega

lemma zc_code (a : S) : ∀ (p : ℕ) (σ : BarFlag S p), σ 0 = a →
    (∀ i : Fin (p + 1), B.rank (σ i) + i.val = B.rank a) →
    ∀ W : Finset (Fin (B.rank a + 1)), W.card = p + 1 → Ec B a (σ (Fin.last p)) ⊂ W →
    zc (sgn B a) p W (code B a σ) =
      (∏ i : Fin p, ((B.ε (σ i.castSucc) (σ i.succ) : ℤˣ) : ℤ)) *
        (sgn B a (Ec B a (σ (Fin.last p))) W : ℤ) := by
  intro p
  induction p with
  | zero =>
    intro σ h0 _ W _ _
    have : code B a σ = ∅ := by simp [code]
    have e : σ (Fin.last 0) = a := h0
    rw [this, e, Ec_self]
    simp [zc]
  | succ p ih =>
    intro σ h0 hsat W hW hsub
    let τ : BarFlag S p := (Fin.castSuccOrderEmb).trans σ
    have hτ0 : τ 0 = a := by
      show σ (Fin.castSucc 0) = a
      rw [Fin.castSucc_zero]
      exact h0
    have hmc : (Ec B a (σ (Fin.last (p + 1)))).card = p + 1 := by
      have h1 := Ec_card B (le_flag h0 (Fin.last (p + 1)))
      have h2 := hsat (Fin.last (p + 1))
      rw [Fin.val_last] at h2
      omega
    have : (W \ Ec B a (σ (Fin.last (p + 1)))).card = 1 := by
      rw [Finset.card_sdiff hsub.subset]
      omega
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 this
    have hvW : v ∈ W := (Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)).1
    have hWv : W.erase v = Ec B a (σ (Fin.last (p + 1))) := by
      rw [Finset.erase_eq, ← hv, Finset.sdiff_sdiff_eq_self hsub.subset]
    have hmem : Ec B a (σ (Fin.last (p + 1))) ∈ code B a σ :=
      Finset.mem_image.2 ⟨Fin.last p, Finset.mem_univ _, by rw [Fin.succ_last]⟩
    have hcode : (code B a σ).erase (Ec B a (σ (Fin.last (p + 1)))) = code B a τ := by
      have e : flagFace σ (Fin.last p).succ = τ := by
        refine DFunLike.ext _ _ fun i => ?_
        show σ ((Fin.last p).succ.succAbove i) = σ i.castSucc
        rw [Fin.succ_last, Fin.succAbove_last]
      rw [← e, code_face B σ h0, Fin.succ_last]
    have htop := zc_top (sgn B a) p W (by omega) hvW (code B a σ) (by rw [hWv]; exact hmem)
    rw [hWv, hcode] at htop
    have hτsat : ∀ i : Fin (p + 1), B.rank (τ i) + i.val = B.rank a := fun i => hsat i.castSucc
    have hsub' : Ec B a (τ (Fin.last p)) ⊂ Ec B a (σ (Fin.last (p + 1))) :=
      E_strict B h0 (Fin.castSucc_lt_last _)
    rw [htop, ih τ hτ0 hτsat _ hmc hsub', Fin.prod_univ_castSucc]
    have e1 : sgn B a (Ec B a (τ (Fin.last p))) (Ec B a (σ (Fin.last (p + 1)))) =
        B.ε (σ (Fin.last p).castSucc) (σ (Fin.last (p + 1))) :=
      sgn_E B (le_flag h0 _) (le_flag h0 _)
    have hp : ∏ i : Fin p, ((B.ε (τ i.castSucc) (τ i.succ) : ℤˣ) : ℤ) =
        ∏ i : Fin p, ((B.ε (σ i.castSucc.castSucc) (σ i.castSucc.succ) : ℤˣ) : ℤ) :=
      Finset.prod_congr rfl fun i _ => by
        rw [Fin.succ_castSucc]
        rfl
    rw [e1, hp, Fin.succ_last]
    ring

lemma chainSign_eq (a : S) {n : ℕ} (hn : n = B.rank a) (σ : BarFlag S n) (h0 : σ 0 = a) :
    zc (sgn B a) n Finset.univ (code B a σ) = (chainSign B σ : ℤ) := by
  subst hn
  rw [zc_code B a _ σ h0 (rank_flag B σ h0) Finset.univ (by simp)
    (Finset.ssubset_univ_iff.2 (Ec_ne_univ B (le_flag h0 _))), sgn_top B (le_flag h0 _)]
  simp [chainSign, Units.val_mul, Units.coe_prod]

/-- **Local exactness** of the flags starting at `a`. -/
theorem local_exact (a : S) (p : ℕ) (x : BarFlag S p → M) (hx : ∀ σ, σ 0 ≠ a → x σ = 0)
    (hc : ∀ D, bd Finset.univ (xf B a x) D = 0) :
    (p = B.rank a → ∃ c : M, ∀ σ : BarFlag S p,
      x σ = if σ 0 = a then (chainSign B σ : ℤ) • c else 0) ∧
    (p < B.rank a → ∃ y : BarFlag S (p + 1) → M, (∀ σ, σ 0 ≠ a → y σ = 0) ∧
      ∀ ρ, bdS y ρ = x ρ) := by
  have H := exactness (sgn B a) (B.rank a) Finset.univ (by simp) (diamond_sgn B a) p
    (xf B a x) (xf_supp B a x) hc
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨c, h⟩ := H.1 hp
    refine ⟨c, fun σ => ?_⟩
    split
    · next h0 =>
      subst hp
      rw [← xf_code B x h0, h, chainSign_eq B a rfl σ h0]
    · next h0 => exact hx σ h0
  · obtain ⟨yf, hy, hbd⟩ := H.2 hp
    refine ⟨fun σ => if σ 0 = a then yf (code B a σ) else 0, fun σ h => if_neg h, fun ρ => ?_⟩
    have hxf : xf B a (fun σ : BarFlag S (p + 1) => if σ 0 = a then yf (code B a σ) else 0) =
        yf := by
      funext C
      by_cases h : ∃ σ : BarFlag S (p + 1), σ 0 = a ∧ code B a σ = C
      · obtain ⟨σ, h0, rfl⟩ := h
        rw [xf_code B _ h0, if_pos h0]
      · have h1 : yf C = 0 := by
          by_contra h'
          obtain ⟨h2, h3⟩ := hy C h'
          exact h (code_surj B a (p + 1) C h2 h3)
        rw [h1]
        by_contra h'
        exact h (xf_ne B h')
    by_cases hρ : ρ 0 = a
    · rw [bdS_eq B a _ (fun σ h => if_neg h) ρ hρ, hxf, hbd, xf_code B x hρ]
    · rw [hx ρ hρ]
      exact bdS_ne_start (fun σ h => if_neg h) hρ

lemma exists_maxflag (a : S) : ∃ σ : BarFlag S (B.rank a), σ 0 = a := by
  let f : Fin (B.rank a) → Finset (Fin (B.rank a + 1)) := fun i => Finset.Iic i.castSucc
  have hf : Function.Injective f := fun i j h => Fin.castSucc_injective _
    (le_antisymm (Finset.Iic_subset_Iic.1 (le_of_eq h)) (Finset.Iic_subset_Iic.1 (le_of_eq h.symm)))
  have hC : IsCh Finset.univ (Finset.univ.image f) := by
    refine ⟨fun T hT => ?_, fun A hA A' hA' => ?_⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hT
      refine ⟨⟨i.castSucc, Finset.mem_Iic.2 le_rfl⟩, Finset.ssubset_univ_iff.2 fun h => ?_⟩
      have : Fin.last (B.rank a) ∈ f i := by
        rw [h]
        exact Finset.mem_univ _
      exact absurd (Finset.mem_Iic.1 this) (not_le.2 (Fin.castSucc_lt_last i))
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hA
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hA'
      rcases le_total i j with h | h
      · exact Or.inl (Finset.Iic_subset_Iic.2 (Fin.castSucc_le_castSucc_iff.2 h))
      · exact Or.inr (Finset.Iic_subset_Iic.2 (Fin.castSucc_le_castSucc_iff.2 h))
  obtain ⟨σ, h0, _⟩ := code_surj B a (B.rank a) _ hC
    (by rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin])
  exact ⟨σ, h0⟩

lemma chain_smul_zero (a : S) (c : M)
    (h : ∀ σ : BarFlag S (B.rank a), σ 0 = a → (chainSign B σ : ℤ) • c = 0) : c = 0 := by
  obtain ⟨σ, h0⟩ := exists_maxflag B a
  have := congrArg (fun z => (chainSign B σ : ℤ) • z) (h σ h0)
  simpa [smul_smul, ← Units.val_mul, Int.units_mul_self] using this

lemma bdS_chainSign (a : S) (p : ℕ) (hp : p + 1 = B.rank a) (ρ : BarFlag S p) :
    bdS (fun σ : BarFlag S (p + 1) => if σ 0 = a then (chainSign B σ : ℤ) else 0) ρ = 0 := by
  by_cases hρ : ρ 0 = a
  swap
  · exact bdS_ne_start (fun σ h => if_neg h) hρ
  rw [bdS_eq B a _ (fun σ h => if_neg h) ρ hρ]
  have : xf B a (fun σ : BarFlag S (p + 1) => if σ 0 = a then (chainSign B σ : ℤ) else 0) =
      zc (sgn B a) (p + 1) Finset.univ := by
    funext C
    by_cases h : ∃ σ : BarFlag S (p + 1), σ 0 = a ∧ code B a σ = C
    · obtain ⟨σ, h0, rfl⟩ := h
      rw [xf_code B _ h0, if_pos h0, chainSign_eq B a hp σ h0]
    · have h1 : zc (sgn B a) (p + 1) Finset.univ C = 0 := by
        by_contra h'
        obtain ⟨h2, h3⟩ := zc_supp (sgn B a) (p + 1) Finset.univ
          (by rw [Finset.card_univ, Fintype.card_fin, hp]) C h'
        exact h (code_surj B a (p + 1) C h2 h3)
      rw [h1]
      by_contra h'
      exact h (xf_ne B h')
  rw [this]
  exact bd_zc (sgn B a) (p + 1) Finset.univ (by rw [Finset.card_univ, Fintype.card_fin, hp])
    (diamond_sgn B a) _

end Strata

/-! ## 3. The two complexes -/

section Total

variable {S : Type} [PartialOrder S] [Fintype S] (B : BoolStrata S)
variable {R : Type} [CommRing R] (G : S ⥤ ComplexOf R)

noncomputable local instance barFintype' (p : ℕ) : Fintype (BarFlag S p) :=
  @Fintype.ofFinite _ (Finite.of_injective (fun σ : BarFlag S p => (σ : Fin (p + 1) → S))
    DFunLike.coe_injective)

/-- The structure map followed by an identification of degrees. -/
def tr {c b : S} (h : c ≤ b) {k l : ℤ} (e : k = l) : (G.obj c).X k →ₗ[R] (G.obj b).X l :=
  ((G.map (homOfLE h)).f k ≫ ((G.obj b).XIsoOfEq e).hom).hom

omit [Fintype S] in
lemma tr_refl (c : S) (k : ℤ) (v : (G.obj c).X k) : tr G (le_refl c) (rfl : k = k) v = v := by
  have h : homOfLE (le_refl c) = 𝟙 c := rfl
  show ((G.obj c).XIsoOfEq (rfl : k = k)).hom ((G.map (homOfLE (le_refl c))).f k v) = v
  rw [h, G.map_id]
  rfl

omit [Fintype S] in
lemma tr_tr {c b d : S} (h1 : c ≤ b) (h2 : b ≤ d) {k l m : ℤ} (e1 : k = l) (e2 : l = m)
    (v : (G.obj c).X k) :
    tr G h2 e2 (tr G h1 e1 v) = tr G (h1.trans h2) (e1.trans e2) v := by
  subst e1 e2
  have h : homOfLE (h1.trans h2) = homOfLE h1 ≫ homOfLE h2 := rfl
  show (G.map (homOfLE h2)).f k ((G.map (homOfLE h1)).f k v) =
    (G.map (homOfLE (h1.trans h2))).f k v
  rw [h, G.map_comp]
  rfl

omit [Fintype S] in
lemma tr_d {c b : S} (h : c ≤ b) {k l k' l' : ℤ} (e : k = l) (e' : k' = l')
    (v : (G.obj c).X k) :
    (G.obj b).d l l' (tr G h e v) = tr G h e' ((G.obj c).d k k' v) := by
  subst e e'
  show (G.obj b).d k k' ((G.map (homOfLE h)).f k v) =
    (G.map (homOfLE h)).f k' ((G.obj c).d k k' v)
  rw [← ModuleCat.comp_apply, ← ModuleCat.comp_apply, (G.map (homOfLE h)).comm k k']

omit [Fintype S] in
lemma tr_eq_zero {c b : S} (h : c = b) {k : ℤ} {v : (G.obj c).X k}
    (hv : tr G h.le (rfl : k = k) v = 0) : v = 0 := by
  subst h
  rwa [tr_refl] at hv

lemma negpow_smul {N : Type} [AddCommGroup N] [Module R N] (n : ℕ) (v : N) :
    ((-1 : R) ^ n) • v = ((-1 : ℤ) ^ n) • v := by
  induction n with
  | zero => rw [pow_zero, pow_zero, one_smul, one_smul]
  | succ n ih => rw [pow_succ, pow_succ, mul_neg_one, mul_neg_one, neg_smul, neg_smul, ih]

lemma negpow_cancel {N : Type} [AddCommGroup N] (n : ℕ) (v : N) :
    ((-1 : ℤ) ^ n) • (((-1 : ℤ) ^ n) • v) = v := by
  rw [smul_smul, ← mul_pow]
  simp

/-! ### Components of the homotopy colimit -/

/-- The component of an element of the homotopy colimit at a flag. -/
def comp' (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    flagSum (firstDiagram G) q →ₗ[R] (G.obj (σ 0)).X (q + p) :=
  (DirectSum.component R (BarFlag S p)
      (fun τ => ↥((flagValue (firstDiagram G) τ).X (q + p))) σ).comp
    (DirectSum.component R ℕ (fun r => flagColumn (firstDiagram G) r (q + r)) p)

lemma comp_sumIn (q : ℤ) (p : ℕ) (σ : BarFlag S p)
    (y : flagColumn (firstDiagram G) p (q + p)) :
    comp' G q p σ (flagSumIn (firstDiagram G) p q y) =
      DirectSum.component R (BarFlag S p)
        (fun τ => ↥((flagValue (firstDiagram G) τ).X (q + p))) σ y := by
  unfold comp' flagSumIn
  change DirectSum.component R (BarFlag S p)
      (fun τ => ↥((flagValue (firstDiagram G) τ).X (q + p))) σ
      (DirectSum.component R ℕ (fun r => flagColumn (firstDiagram G) r (q + r)) p
        (DirectSum.lof R ℕ (fun r => flagColumn (firstDiagram G) r (q + r)) p y)) = _
  rw [DirectSum.component.lof_self]

lemma comp_same (q : ℤ) (p : ℕ) (σ : BarFlag S p) (v : (G.obj (σ 0)).X (q + p)) :
    comp' G q p σ (flagSumIn (firstDiagram G) p q
      (flagIn (firstDiagram G) p (q + p) σ v)) = v := by
  rw [comp_sumIn]
  exact DirectSum.component.lof_self R σ _

lemma comp_flag_ne {q : ℤ} {p : ℕ} {σ σ' : BarFlag S p} (h : σ' ≠ σ)
    (v : (G.obj (σ' 0)).X (q + p)) :
    comp' G q p σ (flagSumIn (firstDiagram G) p q
      (flagIn (firstDiagram G) p (q + p) σ' v)) = 0 := by
  rw [comp_sumIn]
  unfold flagIn
  rw [DirectSum.component.of, dif_neg h]

lemma comp_col_ne {q : ℤ} {p p' : ℕ} (h : p' ≠ p) (σ : BarFlag S p)
    (y : flagColumn (firstDiagram G) p' (q + p')) :
    comp' G q p σ (flagSumIn (firstDiagram G) p' q y) = 0 := by
  unfold comp' flagSumIn
  refine (congrArg (DirectSum.component R (BarFlag S p)
    (fun τ => ↥((flagValue (firstDiagram G) τ).X (q + p))) σ) ?_).trans (map_zero _)
  rw [DirectSum.component.of, dif_neg h]

lemma flag_ext {q : ℤ} {z z' : flagSum (firstDiagram G) q}
    (h : ∀ (p : ℕ) (σ : BarFlag S p), comp' G q p σ z = comp' G q p σ z') : z = z' :=
  DirectSum.ext_component R fun p => DirectSum.ext_component R fun σ => h p σ

/-- The component at a flag starting at `a`, seen in `G a`. -/
def ca (a : S) (q : ℤ) (p : ℕ) (σ : BarFlag S p) :
    flagSum (firstDiagram G) q →ₗ[R] (G.obj a).X (q + p) :=
  if h : σ 0 = a then (tr G h.le rfl).comp (comp' G q p σ) else 0

lemma ca_pos {a : S} {q : ℤ} {p : ℕ} {σ : BarFlag S p} (h : σ 0 = a)
    (z : flagSum (firstDiagram G) q) : ca G a q p σ z = tr G h.le rfl (comp' G q p σ z) := by
  rw [ca, dif_pos h, LinearMap.comp_apply]

lemma ca_neg {a : S} {q : ℤ} {p : ℕ} {σ : BarFlag S p} (h : σ 0 ≠ a)
    (z : flagSum (firstDiagram G) q) : ca G a q p σ z = 0 := by
  rw [ca, dif_neg h, LinearMap.zero_apply]

lemma ca_self (q : ℤ) (p : ℕ) (σ : BarFlag S p) (z : flagSum (firstDiagram G) q) :
    ca G (σ 0) q p σ z = comp' G q p σ z := by
  rw [ca_pos G rfl]
  exact tr_refl G _ _ _

omit [Fintype S] in
lemma face_le {p : ℕ} {σ : BarFlag S (p + 1)} {i : Fin (p + 2)} {ρ : BarFlag S p}
    (h : flagFace σ i = ρ) : σ 0 ≤ ρ 0 := by
  rw [← h]
  exact σ.monotone (Fin.zero_le _)

lemma comp_ver (q : ℤ) (p : ℕ) (ρ : BarFlag S p) (z : flagSum (firstDiagram G) q) :
    comp' G (q + 1) p ρ (flagVer (firstDiagram G) q z) =
      ((-1 : R) ^ p) • (G.obj (ρ 0)).d (q + p) (q + 1 + p) (comp' G q p ρ z) := by
  have : (comp' G (q + 1) p ρ).comp (flagVer (firstDiagram G) q) =
      ((-1 : R) ^ p) • (((G.obj (ρ 0)).d (q + p) (q + 1 + p)).hom.comp (comp' G q p ρ)) := by
    refine DirectSum.linearMap_ext R fun p' => DirectSum.linearMap_ext R fun σ =>
      LinearMap.ext fun v => ?_
    show comp' G (q + 1) p ρ (flagVer (firstDiagram G) q (flagSumIn (firstDiagram G) p' q
        (flagIn (firstDiagram G) p' (q + p') σ v))) =
      ((-1 : R) ^ p) • (G.obj (ρ 0)).d (q + p) (q + 1 + p) (comp' G q p ρ
        (flagSumIn (firstDiagram G) p' q (flagIn (firstDiagram G) p' (q + p') σ v)))
    rw [flagVer_in, map_smul, flagInternal_in]
    by_cases hp : p' = p
    · subst hp
      by_cases hσ : σ = ρ
      · subst hσ
        rw [comp_same, comp_same]
        rfl
      · simp only [comp_flag_ne G hσ, comp_flag_ne G hσ, smul_zero, map_zero, smul_zero]
    · simp only [comp_col_ne G hp, comp_col_ne G hp, smul_zero, map_zero, smul_zero]
  exact LinearMap.congr_fun this z

/-- The horizontal differential, component by component. -/
def horR (q : ℤ) (p : ℕ) (ρ : BarFlag S p) :
    flagSum (firstDiagram G) q →ₗ[R] (G.obj (ρ 0)).X (q + 1 + p) :=
  ∑ σ : BarFlag S (p + 1), ∑ i : Fin (p + 2),
    if h : flagFace σ i = ρ then
      ((-1 : ℤ) ^ (i : ℕ)) • (tr G (face_le h) (flag_succ_eq q p)).comp (comp' G q (p + 1) σ)
    else 0

lemma horR_apply (q : ℤ) (p : ℕ) (ρ : BarFlag S p) (z : flagSum (firstDiagram G) q) :
    horR G q p ρ z = ∑ σ : BarFlag S (p + 1), ∑ i : Fin (p + 2),
      if h : flagFace σ i = ρ then
        ((-1 : ℤ) ^ (i : ℕ)) • tr G (face_le h) (flag_succ_eq q p) (comp' G q (p + 1) σ z)
      else 0 := by
  unfold horR
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> rfl

lemma hstep_comp {p : ℕ} {k k' : ℤ} (e : k = k') (σ' : BarFlag S (p + 1))
    (v : (G.obj (σ' 0)).X k) (ρ : BarFlag S p) :
    DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue (firstDiagram G) τ).X k')) ρ
        (flagHStep (firstDiagram G) p e (flagIn (firstDiagram G) (p + 1) k σ' v)) =
      ∑ i : Fin (p + 2), if h : flagFace σ' i = ρ then
        ((-1 : ℤ) ^ (i : ℕ)) • tr G (face_le h) e v else 0 := by
  subst e
  show DirectSum.component R (BarFlag S p) (fun τ => ↥((flagValue (firstDiagram G) τ).X k)) ρ
    (flagHorizontal (firstDiagram G) p k (flagIn (firstDiagram G) (p + 1) k σ' v)) = _
  rw [flagHorizontal_in, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [negpow_smul, map_zsmul]
  split
  · next h =>
    subst h
    unfold flagIn
    rw [DirectSum.component.lof_self]
    rfl
  · next h =>
    unfold flagIn
    rw [DirectSum.component.of, dif_neg h, smul_zero]

lemma comp_hor (q : ℤ) (p : ℕ) (ρ : BarFlag S p) (z : flagSum (firstDiagram G) q) :
    comp' G (q + 1) p ρ (flagHor (firstDiagram G) q z) = horR G q p ρ z := by
  have : (comp' G (q + 1) p ρ).comp (flagHor (firstDiagram G) q) = horR G q p ρ := by
    refine DirectSum.linearMap_ext R fun p' => DirectSum.linearMap_ext R fun σ' =>
      LinearMap.ext fun v => ?_
    show comp' G (q + 1) p ρ (flagHor (firstDiagram G) q (flagSumIn (firstDiagram G) p' q
        (flagIn (firstDiagram G) p' (q + p') σ' v))) =
      horR G q p ρ (flagSumIn (firstDiagram G) p' q (flagIn (firstDiagram G) p' (q + p') σ' v))
    rw [horR_apply]
    cases p' with
    | zero =>
      simp only [flagHor_in_zero, map_zero]
      refine (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => ?_).symm
      split
      · simp only [comp_col_ne G (Nat.succ_ne_zero p).symm, map_zero, smul_zero]
      · rfl
    | succ p' =>
      rw [flagHor_in_succ]
      by_cases hp : p' = p
      · subst hp
        rw [comp_sumIn, hstep_comp, Finset.sum_eq_single σ']
        · refine Finset.sum_congr rfl fun i _ => ?_
          split
          · rw [comp_same]
          · rfl
        · intro σ _ hσ
          refine Finset.sum_eq_zero fun i _ => ?_
          split
          · simp only [comp_flag_ne G (Ne.symm hσ), map_zero, smul_zero]
          · rfl
        · exact fun h => absurd (Finset.mem_univ σ') h
      · rw [comp_col_ne G hp]
        refine (Finset.sum_eq_zero fun σ _ => Finset.sum_eq_zero fun i _ => ?_).symm
        split
        · simp only [comp_col_ne G (fun h => hp (Nat.succ_injective h)), map_zero, smul_zero]
        · rfl
  exact LinearMap.congr_fun this z

/-- The total differential at a flag starting at `a`. -/
lemma ca_flagD (q : ℤ) (p : ℕ) (ρ : BarFlag S p) (a : S) (hρ : ρ 0 = a)
    (z : flagSum (firstDiagram G) q) :
    ca G a (q + 1) p ρ (flagD (firstDiagram G) q z) =
      ((-1 : ℤ) ^ p) • (G.obj a).d (q + p) (q + 1 + p) (ca G a q p ρ z) +
      bdS (fun σ : BarFlag S (p + 1) =>
        tr G (le_refl a) (flag_succ_eq q p) (ca G a q (p + 1) σ z)) ρ +
      ∑ σ : BarFlag S (p + 1), if h : flagFace σ 0 = ρ then
        tr G (hρ ▸ face_le h) (flag_succ_eq q p) (comp' G q (p + 1) σ z) else 0 := by
  subst hρ
  rw [ca_self, ca_self, flagD, LinearMap.add_apply, map_add, comp_ver, comp_hor, horR_apply,
    negpow_smul]
  have : ∑ σ : BarFlag S (p + 1), ∑ i : Fin (p + 2), (if h : flagFace σ i = ρ then
        ((-1 : ℤ) ^ (i : ℕ)) • tr G (face_le h) (flag_succ_eq q p) (comp' G q (p + 1) σ z)
      else 0) =
      (∑ σ : BarFlag S (p + 1), if h : flagFace σ 0 = ρ then
        tr G (face_le h) (flag_succ_eq q p) (comp' G q (p + 1) σ z) else 0) +
      bdS (fun σ : BarFlag S (p + 1) =>
        tr G (le_refl (ρ 0)) (flag_succ_eq q p) (ca G (ρ 0) q (p + 1) σ z)) ρ := by
    unfold bdS
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Fin.sum_univ_succ (n := p + 1), Fin.sum_univ_succ (n := p + 1),
      if_neg (fun h => h.1 rfl), zero_add]
    congr 1
    · split
      · rw [Fin.val_zero, pow_zero, one_smul]
      · rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hf : flagFace σ j.succ = ρ
      · rw [dif_pos hf, if_pos ⟨Fin.succ_ne_zero j, hf⟩]
        have h0 : σ 0 = ρ 0 := by rw [← hf, face_zero σ (Fin.succ_ne_zero j)]
        dsimp only
        rw [ca_pos G h0, tr_tr]
      · rw [dif_neg hf, if_neg (fun h => hf h.2)]
  rw [this]
  abel

/-! ### The cellular differential -/

/-- The component of a cellular cochain at a stratum. -/
abbrev cc (n : ℤ) (b : S) : CellTerm B G n →ₗ[R] (G.obj b).X (n + B.rank b) :=
  DirectSum.component R S (fun a => ↥((G.obj a).X (n + B.rank a))) b

omit [Fintype S] in
lemma deg_push (n : ℤ) {a b : ℕ} (h : a = b + 1) : n + (a : ℤ) = n + 1 + (b : ℤ) := by
  omega

lemma cc_lof_same (n : ℤ) (a : S) (y : (G.obj a).X (n + B.rank a)) :
    cc B G n a (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a y) = y :=
  by rw [cc, DirectSum.component.of, dif_pos rfl]

lemma cc_lof_ne (n : ℤ) {a b : S} (h : a ≠ b) (y : (G.obj a).X (n + B.rank a)) :
    cc B G n b (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a y) = 0 := by
  rw [cc, DirectSum.component.of, dif_neg h]

lemma cellDAt_apply (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) :
    cellDAt B G n a x =
      ((-1 : ℤ) ^ B.rank a) • DirectSum.lof R S (fun a => ↥((G.obj a).X (n + 1 + B.rank a))) a
        ((G.obj a).d (n + B.rank a) (n + 1 + B.rank a) x) +
      ∑ c : S, if h : a < c ∧ B.rank a = B.rank c + 1 then
        (B.ε a c : ℤ) • DirectSum.lof R S (fun a => ↥((G.obj a).X (n + 1 + B.rank a))) c
          (tr G h.1.le (deg_push n h.2) x) else 0 := by
  unfold cellDAt
  rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, negpow_smul]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  split <;> rfl

/-- The contribution of the cell `c` to the differential at `b`. -/
def pu (n : ℤ) (w : CellTerm B G n) (c b : S) : (G.obj b).X (n + 1 + B.rank b) :=
  if h : c < b ∧ B.rank c = B.rank b + 1 then
    (B.ε c b : ℤ) • tr G h.1.le (deg_push n h.2) (cc B G n c w) else 0

lemma pu_add (n : ℤ) (u v : CellTerm B G n) (c b : S) :
    pu B G n (u + v) c b = pu B G n u c b + pu B G n v c b := by
  unfold pu
  split
  · rw [map_add, map_add, smul_add]
  · rw [add_zero]

lemma pu_eq_zero (n : ℤ) (w : CellTerm B G n) (c b : S) (h : c < b → cc B G n c w = 0) :
    pu B G n w c b = 0 := by
  unfold pu
  split
  · next hc => simp only [h hc.1, map_zero, smul_zero]
  · rfl

lemma cellD_comp (n : ℤ) (w : CellTerm B G n) (b : S) :
    cc B G (n + 1) b (cellD B G n w) =
      ((-1 : ℤ) ^ B.rank b) • (G.obj b).d (n + B.rank b) (n + 1 + B.rank b) (cc B G n b w) +
        ∑ c : S, pu B G n w c b := by
  induction w using DirectSum.induction_on with
  | H_zero =>
    simp only [map_zero, map_zero, map_zero, map_zero, smul_zero, zero_add]
    exact (Finset.sum_eq_zero fun c _ => pu_eq_zero B G n 0 c b fun _ => map_zero _).symm
  | H_plus u v hu hv =>
    rw [map_add, map_add, hu, hv, map_add, map_add, smul_add]
    rw [Finset.sum_congr rfl fun c _ => pu_add B G n u v c b, Finset.sum_add_distrib]
    abel
  | H_basic a x =>
    rw [← DirectSum.lof_eq_of R]
    have e : cellD B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) =
        cellDAt B G n a x := by simp only [cellD, DirectSum.toModule_lof]
    rw [e, cellDAt_apply, map_add, map_zsmul, map_sum]
    by_cases hab : a = b
    · subst hab
      rw [cc_lof_same, cc_lof_same, Finset.sum_eq_zero, Finset.sum_eq_zero]
      · intro c _
        refine pu_eq_zero B G n _ c a fun hc => ?_
        exact cc_lof_ne B G n hc.ne' x
      · intro c _
        split
        · next h => rw [map_zsmul, cc_lof_ne B G (n + 1) h.1.ne', smul_zero]
        · simp only [map_zero]
    · simp only [cc_lof_ne B G (n + 1) hab, cc_lof_ne B G n hab, map_zero, smul_zero, zero_add]
      rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
      · unfold pu
        split
        · rw [map_zsmul, cc_lof_same, cc_lof_same]
        · simp only [map_zero]
      · intro c _ hc
        exact pu_eq_zero B G n _ c b fun _ => cc_lof_ne B G n (Ne.symm hc) x
      · exact fun h => absurd (Finset.mem_univ a) h
      · intro c _ hc
        split
        · rw [map_zsmul, cc_lof_ne B G (n + 1) hc, smul_zero]
        · simp only [map_zero]
      · exact fun h => absurd (Finset.mem_univ b) h

/-- The cellular differential squares to zero: this is the diamond rule. -/
lemma cellD_sq (n : ℤ) (w : CellTerm B G n) : cellD B G (n + 1) (cellD B G n w) = 0 := by
  refine DirectSum.ext_component R fun b => ?_
  simp only [map_zero]
  show cc B G (n + 1 + 1) b (cellD B G (n + 1) (cellD B G n w)) = 0
  rw [cellD_comp, cellD_comp B G n w b]
  have h0 : (G.obj b).d (n + 1 + B.rank b) (n + 1 + 1 + B.rank b)
      ((G.obj b).d (n + B.rank b) (n + 1 + B.rank b) (cc B G n b w)) = 0 := by
    rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
    rfl
  rw [map_add, map_zsmul, h0, smul_zero, zero_add, map_sum]
  let Q : S → S → (G.obj b).X (n + 1 + 1 + B.rank b) := fun c e =>
    if h : c < b ∧ B.rank c = B.rank b + 1 then
      (B.ε c b : ℤ) • tr G h.1.le (deg_push (n + 1) h.2) (pu B G n w e c) else 0
  have hA : ∀ c, pu B G (n + 1) (cellD B G n w) c b =
      -(((-1 : ℤ) ^ B.rank b) • (G.obj b).d (n + 1 + B.rank b) (n + 1 + 1 + B.rank b)
        (pu B G n w c b)) + ∑ e, Q c e := by
    intro c
    by_cases h : c < b ∧ B.rank c = B.rank b + 1
    · have h1 : pu B G n w c b =
          (B.ε c b : ℤ) • tr G h.1.le (deg_push n h.2) (cc B G n c w) := dif_pos h
      have h2 : pu B G (n + 1) (cellD B G n w) c b =
          (B.ε c b : ℤ) • tr G h.1.le (deg_push (n + 1) h.2)
            (cc B G (n + 1) c (cellD B G n w)) := dif_pos h
      have h3 : ∀ e, Q c e =
          (B.ε c b : ℤ) • tr G h.1.le (deg_push (n + 1) h.2) (pu B G n w e c) :=
        fun e => dif_pos h
      rw [h1, h2, Finset.sum_congr rfl fun e _ => h3 e, cellD_comp, map_add, map_sum, smul_add,
        Finset.smul_sum, map_zsmul, map_zsmul,
        tr_d G h.1.le (deg_push n h.2) (deg_push (n + 1) h.2)]
      congr 1
      have hpow : ((-1 : ℤ) ^ B.rank c) = -((-1 : ℤ) ^ B.rank b) := by
        rw [h.2, pow_succ, mul_neg_one]
      simp only [hpow, neg_smul, map_neg, map_zsmul, smul_neg]
      rw [smul_comm]
    · have h1 : pu B G n w c b = 0 := dif_neg h
      have h2 : pu B G (n + 1) (cellD B G n w) c b = 0 := dif_neg h
      have h3 : ∀ e, Q c e = 0 := fun e => dif_neg h
      simp only [h1, h2, h3, Finset.sum_const_zero, map_zero, smul_zero, neg_zero, add_zero]
  rw [Finset.sum_congr rfl fun c _ => hA c, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    ← Finset.smul_sum, add_neg_cancel_left, Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  by_cases he : e < b ∧ B.rank e = B.rank b + 2
  · have hdeg : n + (B.rank e : ℤ) = n + 1 + 1 + (B.rank b : ℤ) := by
      have := he.2
      omega
    have hQ : ∀ c, Q c e = (if e < c ∧ c < b then ((B.ε e c * B.ε c b : ℤˣ) : ℤ) else 0) •
        tr G he.1.le hdeg (cc B G n e w) := by
      intro c
      by_cases h : e < c ∧ c < b
      · have r1 := rank_lt B h.1
        have r2 := rank_lt B h.2
        have h1 : c < b ∧ B.rank c = B.rank b + 1 := ⟨h.2, by have := he.2; omega⟩
        have h2 : e < c ∧ B.rank e = B.rank c + 1 := ⟨h.1, by have := he.2; omega⟩
        have e1 : Q c e =
            (B.ε c b : ℤ) • tr G h1.1.le (deg_push (n + 1) h1.2) (pu B G n w e c) := dif_pos h1
        have e2 : pu B G n w e c =
            (B.ε e c : ℤ) • tr G h2.1.le (deg_push n h2.2) (cc B G n e w) := dif_pos h2
        rw [e1, e2, map_zsmul, tr_tr, smul_smul, if_pos h, Units.val_mul, mul_comm]
      · rw [if_neg h, zero_smul]
        simp only [Q]
        split
        · next h1 =>
          have e2 : pu B G n w e c = 0 := dif_neg fun h2 => h ⟨h2.1, h1.1⟩
          simp only [e2, map_zero, smul_zero]
        · rfl
    rw [Finset.sum_congr rfl fun c _ => hQ c, ← Finset.sum_smul, B.diamond e b he.1 he.2,
      zero_smul]
  · refine Finset.sum_eq_zero fun c _ => ?_
    simp only [Q]
    split
    · next h1 =>
      have e2 : pu B G n w e c = 0 := by
        refine dif_neg fun h2 => he ⟨h2.1.trans h1.1, ?_⟩
        have := h1.2
        have := h2.2
        omega
      simp only [e2, map_zero, smul_zero]
    · rfl

/-! ### The sum over maximal chains -/

/-- The sum over maximal chains from `a`, as a linear map. -/
def psiLin (n : ℤ) (a : S) : (G.obj a).X (n + B.rank a) →ₗ[R] flagSum (firstDiagram G) n :=
  ∑ σ : BarFlag S (B.rank a),
    if h : σ 0 = a then
      (chainSign B σ : ℤ) • (flagSumIn (firstDiagram G) (B.rank a) n).comp
        ((flagIn (firstDiagram G) (B.rank a) (n + (B.rank a : ℤ)) σ).comp (tr G h.ge rfl))
    else 0

omit [Fintype S] in
lemma eqToHom_f {c b : S} (h : c = b) (k : ℤ) (v : (G.obj c).X k) :
    (eqToHom (congrArg G.obj h)).f k v = tr G h.le rfl v := by
  subst h
  rw [tr_refl]
  simp

lemma psiValue_eq (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) :
    psiValue B G n a x = psiLin B G n a x := by
  unfold psiValue psiLin
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · next h =>
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, eqToHom_f G h.symm]
    rfl
  · rfl

def psiL (n : ℤ) : CellTerm B G n →ₗ[R] flagSum (firstDiagram G) n :=
  DirectSum.toModule R S _ (psiLin B G n)

lemma psiL_lof (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) :
    psiL B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) =
      psiLin B G n a x := by
  simp only [psiL, DirectSum.toModule_lof]

lemma comp_psiLin_col (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) {p : ℕ}
    (hp : p ≠ B.rank a) (ρ : BarFlag S p) : comp' G n p ρ (psiLin B G n a x) = 0 := by
  unfold psiLin
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split
  · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_zsmul,
      comp_col_ne G (Ne.symm hp), smul_zero]
  · simp only [LinearMap.zero_apply, map_zero]

lemma comp_psiLin (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) {p : ℕ} (hp : p = B.rank a)
    (ρ : BarFlag S p) (h0 : ρ 0 = a) :
    comp' G n p ρ (psiLin B G n a x) =
      (chainSign B ρ : ℤ) • tr G h0.ge (show n + (B.rank a : ℤ) = n + p by rw [hp]) x := by
  subst hp
  unfold psiLin
  rw [LinearMap.sum_apply, map_sum, Finset.sum_eq_single ρ]
  · rw [dif_pos h0, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_zsmul,
      comp_same]
    all_goals rfl
  · intro σ _ hσ
    split
    · rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_zsmul,
        comp_flag_ne G hσ, smul_zero]
    · simp only [LinearMap.zero_apply, map_zero]
  · exact fun h => absurd (Finset.mem_univ ρ) h

lemma comp_psiLin_start (n : ℤ) (a : S) (x : (G.obj a).X (n + B.rank a)) {p : ℕ}
    (ρ : BarFlag S p) (h0 : ρ 0 ≠ a) : comp' G n p ρ (psiLin B G n a x) = 0 := by
  by_cases hp : p = B.rank a
  swap
  · exact comp_psiLin_col B G n a x hp ρ
  subst hp
  unfold psiLin
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split
  · next h =>
    have hσ : σ ≠ ρ := fun e => h0 (e ▸ h)
    rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_zsmul,
      comp_flag_ne G hσ, smul_zero]
  · simp only [LinearMap.zero_apply, map_zero]

lemma comp_psiL_col (n : ℤ) (b : S) {p : ℕ} (hp : p ≠ B.rank b) (ρ : BarFlag S p)
    (hρ : ρ 0 = b) (w : CellTerm B G n) : comp' G n p ρ (psiL B G n w) = 0 := by
  induction w using DirectSum.induction_on with
  | H_zero => simp only [map_zero, map_zero]
  | H_plus u v hu hv => rw [map_add, map_add, hu, hv, add_zero]
  | H_basic a x =>
    rw [← DirectSum.lof_eq_of R, psiL_lof]
    by_cases hab : a = b
    · subst hab
      exact comp_psiLin_col B G n a x hp ρ
    · exact comp_psiLin_start B G n a x ρ (by rw [hρ]; exact Ne.symm hab)

lemma comp_psiL (n : ℤ) (b : S) {p : ℕ} (hp : p = B.rank b) (ρ : BarFlag S p) (hρ : ρ 0 = b)
    (w : CellTerm B G n) :
    comp' G n p ρ (psiL B G n w) =
      (chainSign B ρ : ℤ) • tr G hρ.ge (show n + (B.rank b : ℤ) = n + p by rw [hp])
        (cc B G n b w) := by
  induction w using DirectSum.induction_on with
  | H_zero => simp only [map_zero, map_zero, map_zero, map_zero, smul_zero]
  | H_plus u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | H_basic a x =>
    rw [← DirectSum.lof_eq_of R, psiL_lof]
    by_cases hab : a = b
    · subst hab
      rw [cc_lof_same]
      exact comp_psiLin B G n a x hp ρ hρ
    · simp only [comp_psiLin_start B G n a x ρ (show ρ 0 ≠ a by rw [hρ]; exact Ne.symm hab),
        cc_lof_ne B G n hab, map_zero, smul_zero]

lemma chainSign_face {p : ℕ} (σ : BarFlag S (p + 1)) :
    chainSign B σ = B.ε (σ 0) (σ 1) * chainSign B (flagFace σ 0) := by
  unfold chainSign
  rw [Fin.prod_univ_succ, mul_assoc]
  rfl

omit [Fintype S] in
lemma exists_cons {p : ℕ} (a : S) (ρ : BarFlag S p) (h : a < ρ 0) :
    ∃ σ : BarFlag S (p + 1), σ 0 = a ∧ flagFace σ 0 = ρ ∧
      ∀ τ : BarFlag S (p + 1), τ 0 = a → flagFace τ 0 = ρ → τ = σ := by
  have hmono : StrictMono (Fin.cons (α := fun _ => S) a (fun i => ρ i)) := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    induction i using Fin.cases with
    | zero =>
      rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      exact h
    | succ j =>
      rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
      exact ρ.strictMono (Fin.castSucc_lt_succ j)
  refine ⟨OrderEmbedding.ofStrictMono _ hmono, rfl, ?_, fun τ h0 hf => ?_⟩
  · refine DFunLike.ext _ _ fun i => ?_
    show Fin.cons (α := fun _ => S) a (fun i => ρ i) ((0 : Fin (p + 2)).succAbove i) = ρ i
    rw [Fin.zero_succAbove, Fin.cons_succ]
  · refine DFunLike.ext _ _ fun i => ?_
    show τ i = Fin.cons (α := fun _ => S) a (fun i => ρ i) i
    induction i using Fin.cases with
    | zero => rw [Fin.cons_zero, h0]
    | succ j =>
      rw [Fin.cons_succ, ← hf]
      show τ j.succ = τ ((0 : Fin (p + 2)).succAbove j)
      rw [Fin.zero_succAbove]

omit [Fintype S] in
lemma lt_face_zero {p : ℕ} (σ : BarFlag S (p + 1)) : σ 0 < flagFace σ 0 0 := by
  show σ 0 < σ ((0 : Fin (p + 2)).succAbove 0)
  rw [Fin.zero_succAbove]
  exact σ.strictMono (Fin.succ_pos 0)

/-- **`Psi` is a cochain map.** -/
lemma psi_chain (n : ℤ) (w : CellTerm B G n) :
    flagD (firstDiagram G) n (psiL B G n w) = psiL B G (n + 1) (cellD B G n w) := by
  induction w using DirectSum.induction_on with
  | H_zero => simp only [map_zero]
  | H_plus u v hu hv => simp only [map_add, hu, hv]
  | H_basic a x =>
    rw [← DirectSum.lof_eq_of R, psiL_lof]
    have ecell : cellD B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) =
        cellDAt B G n a x := by simp only [cellD, DirectSum.toModule_lof]
    refine flag_ext G fun p ρ => ?_
    obtain ⟨b, hb⟩ : ∃ b, ρ 0 = b := ⟨_, rfl⟩
    refine sub_eq_zero.1 (tr_eq_zero G hb ?_)
    rw [map_sub, sub_eq_zero, ← ca_pos G hb, ← ca_pos G hb, ca_flagD G n p ρ b hb]
    have hsupp : ∀ (m : ℕ) (σ : BarFlag S m), σ 0 ≠ a → comp' G n m σ (psiLin B G n a x) = 0 :=
      fun m σ h => comp_psiLin_start B G n a x σ h
    by_cases hp : p = B.rank b
    swap
    · simp only [ca_pos G hb (psiL B G (n + 1) _), comp_psiL_col B G (n + 1) b hp ρ hb, map_zero]
      by_cases hba : b = a
      · subst hba
        simp only [ca_pos G hb, comp_psiLin_col B G n b x hp ρ, map_zero, smul_zero, zero_add]
        rw [Finset.sum_eq_zero, add_zero]
        · by_cases h1 : p + 1 = B.rank b
          · have e : ∀ σ : BarFlag S (p + 1),
                tr G (le_refl b) (flag_succ_eq n p) (ca G b n (p + 1) σ (psiLin B G n b x)) =
                (if σ 0 = b then (chainSign B σ : ℤ) else 0) •
                  tr G (le_refl b) (show n + (B.rank b : ℤ) = n + 1 + p by omega) x := by
              intro σ
              split
              · next h =>
                rw [ca_pos G h, comp_psiLin B G n b x h1 σ h, map_zsmul, map_zsmul, tr_tr, tr_tr]
              · next h => simp only [ca_neg G h, map_zero, zero_smul]
            rw [funext e, bdS_smul, bdS_chainSign B b p h1, zero_smul]
          · refine bdS_zero (fun σ => ?_) ρ
            by_cases h : σ 0 = b
            · simp only [ca_pos G h, comp_psiLin_col B G n b x h1 σ, map_zero, map_zero]
            · simp only [ca_neg G h, map_zero]
        · intro σ _
          split
          · next h =>
            have : σ 0 ≠ b := by
              have := lt_face_zero σ
              rw [h, hb] at this
              exact this.ne
            simp only [hsupp _ σ this, map_zero]
          · rfl
      · have hz : ∀ (m : ℕ) (σ : BarFlag S m), ca G b n m σ (psiLin B G n a x) = 0 := by
          intro m σ
          by_cases h : σ 0 = b
          · simp only [ca_pos G h, hsupp m σ (by rw [h]; exact hba), map_zero]
          · exact ca_neg G h _
        rw [bdS_zero (fun σ => by simp only [hz, map_zero])]
        simp only [hz, map_zero, smul_zero, zero_add]
        refine Finset.sum_eq_zero fun σ _ => ?_
        split
        · next h =>
          by_cases h0 : σ 0 = a
          · have h1 : p + 1 ≠ B.rank a := fun e => by
              have hab : a < b := by
                have := lt_face_zero σ
                rwa [h, hb, h0] at this
              have := rank_lt B hab
              have := flag_len B hb
              omega
            simp only [comp_psiLin_col B G n a x h1 σ, map_zero]
          · simp only [hsupp _ σ h0, map_zero]
        · rfl
    · have hR : ca G b (n + 1) p ρ (psiL B G (n + 1) (cellD B G n
            (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x))) =
          (chainSign B ρ : ℤ) • tr G (le_refl b)
            (show n + 1 + (B.rank b : ℤ) = n + 1 + p by rw [hp])
            (cc B G (n + 1) b (cellD B G n
              (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x))) := by
        rw [ca_pos G hb, comp_psiL B G (n + 1) b hp ρ hb, map_zsmul, tr_tr]
      rw [hR, cellD_comp]
      by_cases hba : b = a
      · subst hba
        have hpu : ∑ c, pu B G n
            (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) b x) c b = 0 :=
          Finset.sum_eq_zero fun c _ =>
            pu_eq_zero B G n _ c b fun hc => cc_lof_ne B G n hc.ne' x
        rw [hpu, add_zero, cc_lof_same]
        have h1 : p + 1 ≠ B.rank b := by omega
        have hbd : bdS (fun σ : BarFlag S (p + 1) =>
            tr G (le_refl b) (flag_succ_eq n p) (ca G b n (p + 1) σ (psiLin B G n b x))) ρ = 0 := by
          refine bdS_zero (fun σ => ?_) ρ
          by_cases h : σ 0 = b
          · simp only [ca_pos G h, comp_psiLin_col B G n b x h1 σ, map_zero, map_zero]
          · simp only [ca_neg G h, map_zero]
        have hf0 : (∑ σ : BarFlag S (p + 1), if h : flagFace σ 0 = ρ then
            tr G (hb ▸ face_le h) (flag_succ_eq n p) (comp' G n (p + 1) σ (psiLin B G n b x))
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · next h =>
            have : σ 0 ≠ b := by
              have := lt_face_zero σ
              rw [h, hb] at this
              exact this.ne
            simp only [hsupp _ σ this, map_zero]
          · rfl
        rw [hbd, hf0, add_zero, add_zero, ca_pos G hb, comp_psiLin B G n b x hp ρ hb]
        simp only [map_zsmul]
        rw [smul_comm]
        congr 1
        have esign : ((-1 : ℤ) ^ p) = (-1) ^ B.rank b := by rw [hp]
        rw [esign]
        congr 1
        simp only [tr_tr]
        rw [tr_d G _ _ (show n + 1 + (B.rank b : ℤ) = n + 1 + p by rw [hp])]
      · have hz : ∀ (m : ℕ) (σ : BarFlag S m), ca G b n m σ (psiLin B G n a x) = 0 := by
          intro m σ
          by_cases h : σ 0 = b
          · simp only [ca_pos G h, hsupp m σ (by rw [h]; exact hba), map_zero]
          · exact ca_neg G h _
        have hpu : ∑ c, pu B G n
              (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) c b =
            pu B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) a b := by
          refine Finset.sum_eq_single a (fun c _ hc => ?_) (fun h => absurd (Finset.mem_univ a) h)
          exact pu_eq_zero B G n _ c b fun _ => cc_lof_ne B G n (Ne.symm hc) x
        rw [bdS_zero (fun σ => by simp only [hz, map_zero]), hpu]
        simp only [hz, cc_lof_ne B G n (Ne.symm hba), map_zero, smul_zero, zero_add]
        by_cases hab : a < b ∧ B.rank a = B.rank b + 1
        swap
        · have h0 : ∀ v, pu B G n v a b = 0 := fun v => dif_neg hab
          simp only [h0, map_zero, smul_zero]
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · next h =>
            by_cases h0 : σ 0 = a
            · have h1 : p + 1 ≠ B.rank a := fun e => by
                refine hab ⟨?_, by omega⟩
                have := lt_face_zero σ
                rwa [h, hb, h0] at this
              simp only [comp_psiLin_col B G n a x h1 σ, map_zero]
            · simp only [hsupp _ σ h0, map_zero]
          · rfl
        have h1 : p + 1 = B.rank a := by omega
        have haρ : a < ρ 0 := by
          rw [hb]
          exact hab.1
        obtain ⟨σ₀, h0, hf, huniq⟩ := exists_cons a ρ haρ
        rw [Finset.sum_eq_single σ₀]
        · have e : pu B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) a b =
              (B.ε a b : ℤ) • tr G hab.1.le (deg_push n hab.2) x := by
            rw [pu, dif_pos hab, cc_lof_same]
          have es : chainSign B σ₀ = B.ε a b * chainSign B ρ := by
            have h1' : σ₀ 1 = b := by
              have : flagFace σ₀ 0 0 = σ₀ 1 := by
                show σ₀ ((0 : Fin (p + 2)).succAbove 0) = σ₀ 1
                rw [Fin.zero_succAbove, Fin.succ_zero_eq_one]
              rw [← this, hf, hb]
            rw [chainSign_face, h0, h1', hf]
          rw [dif_pos hf, comp_psiLin B G n a x h1 σ₀ h0, e, es]
          simp only [map_zsmul, tr_tr, smul_smul]
          rw [Units.val_mul, mul_comm]
        · intro σ _ hσ
          split
          · next h =>
            by_cases h0' : σ 0 = a
            · exact absurd (huniq σ h0' h) hσ
            · simp only [hsupp _ σ h0', map_zero]
          · rfl
        · exact fun h => absurd (Finset.mem_univ σ₀) h

lemma ca_psiL_col (n : ℤ) (a : S) {p : ℕ} (hp : p ≠ B.rank a) (ρ : BarFlag S p) (hρ : ρ 0 = a)
    (w : CellTerm B G n) : ca G a n p ρ (psiL B G n w) = 0 := by
  simp only [ca_pos G hρ, comp_psiL_col B G n a hp ρ hρ, map_zero]

lemma ca_psiL (n : ℤ) (a : S) {p : ℕ} (hp : p = B.rank a) (ρ : BarFlag S p) (hρ : ρ 0 = a)
    (w : CellTerm B G n) :
    ca G a n p ρ (psiL B G n w) =
      (chainSign B ρ : ℤ) • tr G (le_refl a) (show n + (B.rank a : ℤ) = n + p by rw [hp])
        (cc B G n a w) := by
  rw [ca_pos G hρ, comp_psiL B G n a hp ρ hρ, map_zsmul, tr_tr]

/-! ### The cone of `Psi` is acyclic -/

set_option maxHeartbeats 2000000 in
theorem cone_acyclic (k : ℤ) : ∀ (N : ℕ) (U : Finset S), U.card = N →
    (∀ c ∈ U, ∀ e, c ≤ e → e ∈ U) →
    ∀ (w : CellTerm B G (k + 1 + 1)) (z : flagSum (firstDiagram G) (k + 1)),
    (∀ a ∉ U, cc B G (k + 1 + 1) a w = 0) →
    (∀ (p : ℕ) (σ : BarFlag S p), σ 0 ∉ U → comp' G (k + 1) p σ z = 0) →
    cellD B G (k + 1 + 1) w = 0 →
    flagD (firstDiagram G) (k + 1) z = psiL B G (k + 1 + 1) w →
    ∃ (w' : CellTerm B G (k + 1)) (y : flagSum (firstDiagram G) k),
      cellD B G (k + 1) w' = w ∧ psiL B G (k + 1) w' + flagD (firstDiagram G) k y = z := by
  intro N
  induction N with
  | zero =>
    intro U hU _ w z hw hz _ _
    have hU0 : U = ∅ := Finset.card_eq_zero.1 hU
    have hw0 : w = 0 := DirectSum.ext_component R fun a => by
      simp only [map_zero]
      exact hw a (by simp [hU0])
    have hz0 : z = 0 := flag_ext G fun p σ => by
      simp only [map_zero]
      exact hz p σ (by simp [hU0])
    exact ⟨0, 0, by simp only [hw0, map_zero], by simp only [hz0, map_zero, map_zero, add_zero]⟩
  | succ N ih =>
    intro U hU hup w z hw hz hdw hdz
    obtain ⟨a, haU, hmin⟩ := U.exists_minimal (Finset.card_pos.1 (by omega))
    have hlow : ∀ c, c < a → c ∉ U := fun c hc hcU => hmin c hcU hc
    have hdwa : (G.obj a).d (k + 1 + 1 + B.rank a) (k + 1 + 1 + 1 + B.rank a)
        (cc B G (k + 1 + 1) a w) = 0 := by
      have h := congrArg (cc B G (k + 1 + 1 + 1) a) hdw
      simp only [cellD_comp, map_zero] at h
      have h2 : ∑ c, pu B G (k + 1 + 1) w c a = 0 := Finset.sum_eq_zero fun c _ =>
        pu_eq_zero B G _ w c a fun hc => hw c (hlow c hc)
      rw [h2, add_zero] at h
      have := congrArg (fun v => ((-1 : ℤ) ^ B.rank a) • v) h
      simpa only [negpow_cancel, smul_zero] using this
    have hco : ∀ (p : ℕ) (ρ : BarFlag S p), ρ 0 = a →
        ((-1 : ℤ) ^ p) • (G.obj a).d (k + 1 + p) (k + 1 + 1 + p) (ca G a (k + 1) p ρ z) +
          bdS (fun σ : BarFlag S (p + 1) =>
            tr G (le_refl a) (flag_succ_eq (k + 1) p) (ca G a (k + 1) (p + 1) σ z)) ρ =
          ca G a (k + 1 + 1) p ρ (psiL B G (k + 1 + 1) w) := by
      intro p ρ hρ
      have h := ca_flagD G (k + 1) p ρ a hρ z
      rw [hdz] at h
      have hf0 : (∑ σ : BarFlag S (p + 1), if h : flagFace σ 0 = ρ then
          tr G (hρ ▸ face_le h) (flag_succ_eq (k + 1) p) (comp' G (k + 1) (p + 1) σ z)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun σ _ => ?_
        split
        · next hf =>
          have : σ 0 < a := by
            have := lt_face_zero σ
            rwa [hf, hρ] at this
          simp only [hz _ σ (hlow _ this), map_zero]
        · rfl
      rw [hf0, add_zero] at h
      exact h.symm
    let u : ((p : ℕ) → BarFlag S p → (G.obj a).X (k + p)) → (p : ℕ) → BarFlag S p →
        (G.obj a).X (k + 1 + p) := fun Y p ρ =>
      ca G a (k + 1) p ρ z - ((-1 : ℤ) ^ p) • (G.obj a).d (k + p) (k + 1 + p) (Y p ρ)
    have hu : ∀ Y : (p : ℕ) → BarFlag S p → (G.obj a).X (k + p),
        (∀ p σ, σ 0 ≠ a → Y p σ = 0) → ∀ p (σ : BarFlag S p), σ 0 ≠ a → u Y p σ = 0 := by
      intro Y hY p σ h
      simp only [u]
      simp only [ca_neg G h, hY p σ h, map_zero, smul_zero, sub_zero]
    have stair : ∀ m, m ≤ B.rank a →
        ∃ Y : (p : ℕ) → BarFlag S p → (G.obj a).X (k + p),
          (∀ p σ, σ 0 ≠ a → Y p σ = 0) ∧ (∀ p, m < p → Y p = 0) ∧
          (∀ p, p < m → ∀ ρ : BarFlag S p, ρ 0 = a →
            u Y p ρ = bdS (fun σ : BarFlag S (p + 1) =>
              tr G (le_refl a) (flag_succ_eq k p) (Y (p + 1) σ)) ρ) ∧
          (∀ D, bd Finset.univ (xf B a (u Y m)) D = 0) := by
      intro m
      induction m with
      | zero =>
        intro _
        exact ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ => rfl,
          fun p hp => absurd hp (Nat.not_lt_zero p), fun D => closed_zero B a _ D⟩
      | succ m ihm =>
        intro hm
        obtain ⟨Y, hY, hY0, hrel, hcl⟩ := ihm (by omega)
        obtain ⟨y', hy', hbd⟩ := (local_exact B a m (u Y m) (hu Y hY m) hcl).2 (by omega)
        let Y' := Function.update Y (m + 1)
          (fun σ => tr G (le_refl a) (flag_succ_eq k m).symm (y' σ))
        have hne : ∀ p, p ≠ m + 1 → Y' p = Y p := fun p h => Function.update_noteq h _ _
        have htop : ∀ σ : BarFlag S (m + 1),
            Y' (m + 1) σ = tr G (le_refl a) (flag_succ_eq k m).symm (y' σ) := fun σ => by
          simp only [Y', Function.update_same]
        have hy1 : ∀ σ : BarFlag S (m + 1),
            tr G (le_refl a) (flag_succ_eq k m) (Y' (m + 1) σ) = y' σ := fun σ => by
          rw [htop, tr_tr]
          exact tr_refl G _ _ _
        have hY' : ∀ p σ, σ 0 ≠ a → Y' p σ = 0 := by
          intro p σ h
          by_cases hp : p = m + 1
          · subst hp
            simp only [htop, hy' σ h, map_zero]
          · rw [hne p hp]
            exact hY p σ h
        have hum : u Y' m = u Y m := by
          funext ρ
          simp only [u]
          rw [hne m (by omega)]
        refine ⟨Y', hY', fun p hp => ?_, fun p hp ρ hρ => ?_, fun D => ?_⟩
        · rw [hne p (by omega)]
          exact hY0 p (by omega)
        · by_cases hpm : p = m
          · subst hpm
            rw [hum, funext hy1, hbd]
          · have h1 : u Y' p ρ = u Y p ρ := by
              simp only [u]
              rw [hne p (by omega)]
            rw [h1, hne (p + 1) (by omega)]
            exact hrel p (by omega) ρ hρ
        · refine closed_succ B a (u Y' (m + 1)) (hu Y' hY' (m + 1)) (fun ρ hρ => ?_) D
          let T := tr G (le_refl a) (flag_succ_eq (k + 1) m)
          have hT : T (bdS (u Y' (m + 1)) ρ) = 0 := by
            have e : ∀ σ : BarFlag S (m + 1), T (u Y' (m + 1) σ) =
                T (ca G a (k + 1) (m + 1) σ z) -
                  ((-1 : ℤ) ^ (m + 1)) • (G.obj a).d (k + 1 + m) (k + 1 + 1 + m) (y' σ) := by
              intro σ
              simp only [u, T]
              rw [map_sub, map_zsmul, ← hy1 σ,
                tr_d G (le_refl a) (flag_succ_eq k m) (flag_succ_eq (k + 1) m)]
            have h1 := bdS_map T.toAddMonoidHom (u Y' (m + 1)) ρ
            have h2 := bdS_map
              ((((-1 : ℤ) ^ (m + 1)) • ((G.obj a).d (k + 1 + m) (k + 1 + 1 + m)).hom
                ).toAddMonoidHom) y' ρ
            change bdS (fun σ => T (u Y' (m + 1) σ)) ρ = T (bdS (u Y' (m + 1)) ρ) at h1
            change bdS (fun σ => ((-1 : ℤ) ^ (m + 1)) •
                (G.obj a).d (k + 1 + m) (k + 1 + 1 + m) (y' σ)) ρ =
              ((-1 : ℤ) ^ (m + 1)) •
                (G.obj a).d (k + 1 + m) (k + 1 + 1 + m) (bdS y' ρ) at h2
            rw [← h1, funext e, bdS_sub, h2, hbd]
            have h3 : (G.obj a).d (k + 1 + m) (k + 1 + 1 + m) (u Y m ρ) =
                (G.obj a).d (k + 1 + m) (k + 1 + 1 + m) (ca G a (k + 1) m ρ z) := by
              simp only [u]
              have : (G.obj a).d (k + 1 + m) (k + 1 + 1 + m)
                  ((G.obj a).d (k + m) (k + 1 + m) (Y m ρ)) = 0 := by
                rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
                rfl
              rw [map_sub, map_zsmul, this, smul_zero, sub_zero]
            have h4 := hco m ρ hρ
            rw [ca_psiL_col B G _ a (by omega) ρ hρ] at h4
            rw [h3, pow_succ, mul_neg_one, neg_smul, sub_neg_eq_add]
            exact (add_comm _ _).trans h4
          have := congrArg (tr G (le_refl a) (flag_succ_eq (k + 1) m).symm) hT
          simp only [map_zero] at this
          simp only [T] at this
          rwa [tr_tr, tr_refl] at this
    obtain ⟨Y, hY, hY0, hrel, hcl⟩ := stair (B.rank a) le_rfl
    obtain ⟨c, hc⟩ := (local_exact B a (B.rank a) (u Y (B.rank a)) (hu Y hY _) hcl).1 rfl
    have hrel' : ∀ (p : ℕ) (ρ : BarFlag S p), ρ 0 = a →
        ca G a (k + 1) p ρ z =
          (if h : p = B.rank a then (chainSign B ρ : ℤ) •
              tr G (le_refl a) (show k + 1 + (B.rank a : ℤ) = k + 1 + p by rw [h]) c else 0) +
            ((-1 : ℤ) ^ p) • (G.obj a).d (k + p) (k + 1 + p) (Y p ρ) +
            bdS (fun σ : BarFlag S (p + 1) =>
              tr G (le_refl a) (flag_succ_eq k p) (Y (p + 1) σ)) ρ := by
      intro p ρ hρ
      rcases lt_trichotomy p (B.rank a) with h | h | h
      · rw [dif_neg h.ne, zero_add, ← hrel p h ρ hρ]
        simp only [u]
        abel
      · subst h
        have h1 : bdS (fun σ : BarFlag S (B.rank a + 1) =>
            tr G (le_refl a) (flag_succ_eq k (B.rank a)) (Y (B.rank a + 1) σ)) ρ = 0 := by
          refine bdS_zero (fun σ => ?_) ρ
          rw [hY0 (B.rank a + 1) (Nat.lt_succ_self _)]
          exact map_zero _
        have h2 := hc ρ
        rw [if_pos hρ] at h2
        rw [dif_pos rfl, h1, add_zero, tr_refl, ← h2]
        simp only [u]
        abel
      · have := flag_len B hρ
        omega
    have hdc : ((-1 : ℤ) ^ B.rank a) • (G.obj a).d (k + 1 + B.rank a) (k + 1 + 1 + B.rank a) c =
        cc B G (k + 1 + 1) a w := by
      refine sub_eq_zero.1 (chain_smul_zero B a _ fun ρ hρ => ?_)
      have h2 := hc ρ
      rw [if_pos hρ] at h2
      have h3 : (chainSign B ρ : ℤ) • (G.obj a).d (k + 1 + B.rank a) (k + 1 + 1 + B.rank a) c =
          (G.obj a).d (k + 1 + B.rank a) (k + 1 + 1 + B.rank a)
            (ca G a (k + 1) (B.rank a) ρ z) := by
        have h0 : (G.obj a).d (k + 1 + B.rank a) (k + 1 + 1 + B.rank a)
            ((G.obj a).d (k + B.rank a) (k + 1 + B.rank a) (Y (B.rank a) ρ)) = 0 := by
          rw [← ModuleCat.comp_apply, HomologicalComplex.d_comp_d]
          rfl
        rw [← map_zsmul, ← h2]
        simp only [u]
        rw [map_sub, map_zsmul, h0, smul_zero, sub_zero]
      have h4 := hco (B.rank a) ρ hρ
      have h5 : bdS (fun σ : BarFlag S (B.rank a + 1) => tr G (le_refl a)
          (flag_succ_eq (k + 1) (B.rank a)) (ca G a (k + 1) (B.rank a + 1) σ z)) ρ = 0 := by
        refine bdS_zero (fun σ => ?_) ρ
        have : σ 0 ≠ a := fun h => by
          have := flag_len B h
          omega
        simp only [ca_neg G this, map_zero]
      rw [h5, add_zero, ca_psiL B G _ a rfl ρ hρ, tr_refl, ← h3] at h4
      rw [smul_sub, smul_comm, h4, sub_self]
    let W : CellTerm B G (k + 1) :=
      DirectSum.lof R S (fun a => ↥((G.obj a).X (k + 1 + B.rank a))) a c
    let Yt : flagSum (firstDiagram G) k :=
      ∑ p ∈ Finset.range (B.rank a + 1), ∑ σ : BarFlag S p,
        if h : σ 0 = a then
          flagSumIn (firstDiagram G) p k (flagIn (firstDiagram G) p (k + p) σ
            (tr G h.ge rfl (Y p σ)))
        else 0
    have hYt : ∀ (p : ℕ) (ρ : BarFlag S p), comp' G k p ρ Yt =
        if h : ρ 0 = a then tr G h.ge rfl (Y p ρ) else 0 := by
      intro p ρ
      simp only [Yt]
      rw [map_sum]
      by_cases hp : p ∈ Finset.range (B.rank a + 1)
      · rw [Finset.sum_eq_single p]
        · rw [map_sum, Finset.sum_eq_single ρ]
          · split
            · rw [comp_same]
            · simp only [map_zero]
          · intro σ _ hσ
            split
            · rw [comp_flag_ne G hσ]
            · simp only [map_zero]
          · exact fun h => absurd (Finset.mem_univ ρ) h
        · intro p' _ hp'
          rw [map_sum]
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · rw [comp_col_ne G hp']
          · simp only [map_zero]
        · exact fun h => absurd hp h
      · have hY1 : Y p = 0 := hY0 p (by
          rw [Finset.mem_range] at hp
          omega)
        rw [Finset.sum_eq_zero]
        · split
          · rw [hY1]
            exact (map_zero _).symm
          · rfl
        · intro p' hp'
          rw [map_sum]
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · rw [comp_col_ne G (fun h : p' = p => hp (h ▸ hp'))]
          · simp only [map_zero]
    have hYa : ∀ (p : ℕ) (ρ : BarFlag S p), ρ 0 = a → ca G a k p ρ Yt = Y p ρ := by
      intro p ρ h
      rw [ca_pos G h, hYt, dif_pos h, tr_tr]
      exact tr_refl G _ _ _
    have hYb : ∀ b, b ≠ a → ∀ (p : ℕ) (ρ : BarFlag S p), ca G b k p ρ Yt = 0 := by
      intro b hb p ρ
      by_cases h : ρ 0 = b
      · simp only [ca_pos G h, hYt, dif_neg (show ¬ρ 0 = a by rw [h]; exact hb), map_zero]
      · exact ca_neg G h _
    have hcomp0 : ∀ (p : ℕ) (σ : BarFlag S p), σ 0 ≠ a → comp' G k p σ Yt = 0 := fun p σ h => by
      rw [hYt, dif_neg h]
    have hw' : ∀ b ∉ U.erase a, cc B G (k + 1 + 1) b (w - cellD B G (k + 1) W) = 0 := by
      intro b hb
      rw [map_sub, cellD_comp]
      by_cases hba : b = a
      · subst b
        have h1 : cc B G (k + 1) a W = c := cc_lof_same B G _ a c
        have h2 : ∑ e, pu B G (k + 1) W e a = 0 := Finset.sum_eq_zero fun e _ =>
          pu_eq_zero B G _ W e a fun he => cc_lof_ne B G _ he.ne' c
        rw [h1, h2, add_zero, hdc, sub_self]
      · have hbU : b ∉ U := fun h => hb (Finset.mem_erase.2 ⟨hba, h⟩)
        have h1 : cc B G (k + 1) b W = 0 := cc_lof_ne B G _ (Ne.symm hba) c
        have h2 : ∑ e, pu B G (k + 1) W e b = 0 := Finset.sum_eq_zero fun e _ => by
          refine pu_eq_zero B G _ W e b fun he => ?_
          by_cases hea : e = a
          · subst e
            exact absurd (hup a haU b he.le) hbU
          · exact cc_lof_ne B G _ (Ne.symm hea) c
        simp only [hw b hbU, h1, h2, map_zero, smul_zero, add_zero, sub_zero]
    have hz' : ∀ (p : ℕ) (ρ : BarFlag S p), ρ 0 ∉ U.erase a →
        comp' G (k + 1) p ρ
          (z - psiL B G (k + 1) W - flagD (firstDiagram G) k Yt) = 0 := by
      intro p ρ hρ
      rw [map_sub, map_sub]
      by_cases hba : ρ 0 = a
      · refine tr_eq_zero G hba ?_
        rw [map_sub, map_sub, ← ca_pos G hba, ← ca_pos G hba, ← ca_pos G hba]
        have hf0 : (∑ σ : BarFlag S (p + 1), if h : flagFace σ 0 = ρ then
            tr G (hba ▸ face_le h) (flag_succ_eq k p) (comp' G k (p + 1) σ Yt) else 0) = 0 := by
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · next hf =>
            have : σ 0 ≠ a := by
              have := lt_face_zero σ
              rw [hf, hba] at this
              exact this.ne
            simp only [hcomp0 _ σ this, map_zero]
          · rfl
        have hfun : (fun σ : BarFlag S (p + 1) =>
              tr G (le_refl a) (flag_succ_eq k p) (ca G a k (p + 1) σ Yt)) =
            fun σ => tr G (le_refl a) (flag_succ_eq k p) (Y (p + 1) σ) := by
          funext σ
          by_cases h : σ 0 = a
          · rw [hYa _ σ h]
          · rw [ca_neg G h, hY _ σ h]
        have hpsi : ca G a (k + 1) p ρ (psiL B G (k + 1) W) =
            if h : p = B.rank a then (chainSign B ρ : ℤ) •
              tr G (le_refl a) (show k + 1 + (B.rank a : ℤ) = k + 1 + p by rw [h]) c else 0 := by
          split
          · next h =>
            rw [ca_psiL B G _ a h ρ hba, show cc B G (k + 1) a W = c from cc_lof_same B G _ a c]
          · next h => exact ca_psiL_col B G _ a h ρ hba W
        rw [ca_flagD G k p ρ a hba, hYa p ρ hba, hfun, hf0, add_zero, hpsi, hrel' p ρ hba]
        abel
      · have hbU : ρ 0 ∉ U := fun h => hρ (Finset.mem_erase.2 ⟨hba, h⟩)
        have h1 : comp' G (k + 1) p ρ (psiL B G (k + 1) W) = 0 := by
          by_cases hp : p = B.rank (ρ 0)
          · rw [comp_psiL B G _ (ρ 0) hp ρ rfl,
              show cc B G (k + 1) (ρ 0) W = 0 from cc_lof_ne B G _ (Ne.symm hba) c]
            simp only [map_zero, smul_zero]
          · exact comp_psiL_col B G _ (ρ 0) hp ρ rfl W
        have h2 : comp' G (k + 1) p ρ (flagD (firstDiagram G) k Yt) = 0 := by
          rw [← ca_self G, ca_flagD G k p ρ (ρ 0) rfl,
            bdS_zero (fun σ => by simp only [hYb _ hba, map_zero])]
          simp only [hYb _ hba, map_zero, smul_zero, zero_add]
          refine Finset.sum_eq_zero fun σ _ => ?_
          split
          · next hf =>
            by_cases h0 : σ 0 = a
            · have : a < ρ 0 := by
                have := lt_face_zero σ
                rwa [hf, h0] at this
              exact absurd (hup a haU _ this.le) hbU
            · simp only [hcomp0 _ σ h0, map_zero]
          · rfl
        rw [hz p ρ hbU, h1, h2, sub_zero, sub_zero]
    have hup' : ∀ c ∈ U.erase a, ∀ e, c ≤ e → e ∈ U.erase a := by
      intro c' hc' e he
      obtain ⟨hca, hcU⟩ := Finset.mem_erase.1 hc'
      refine Finset.mem_erase.2 ⟨fun h => ?_, hup c' hcU e he⟩
      exact hlow c' (lt_of_le_of_ne (h ▸ he) hca) hcU
    have hcard : (U.erase a).card = N := by
      rw [Finset.card_erase_of_mem haU, hU]
      rfl
    have hd' : cellD B G (k + 1 + 1) (w - cellD B G (k + 1) W) = 0 := by
      rw [LinearMap.map_sub, hdw, cellD_sq B G (k + 1) W, sub_zero]
    have he' : flagD (firstDiagram G) (k + 1)
          (z - psiL B G (k + 1) W - flagD (firstDiagram G) k Yt) =
        psiL B G (k + 1 + 1) (w - cellD B G (k + 1) W) := by
      rw [LinearMap.map_sub, LinearMap.map_sub, hdz, psi_chain B G (k + 1) W,
        flagD_sq (firstDiagram G) k Yt, sub_zero, LinearMap.map_sub]
    obtain ⟨w1, y1, h1, h2⟩ := ih (U.erase a) hcard hup'
      (w - cellD B G (k + 1) W) (z - psiL B G (k + 1) W - flagD (firstDiagram G) k Yt) hw' hz'
      hd' he'
    refine ⟨w1 + W, y1 + Yt, by rw [map_add, h1, sub_add_cancel], ?_⟩
    have e : psiL B G (k + 1) (w1 + W) + flagD (firstDiagram G) k (y1 + Yt) =
        (psiL B G (k + 1) w1 + flagD (firstDiagram G) k y1) + psiL B G (k + 1) W +
          flagD (firstDiagram G) k Yt := by
      rw [map_add, map_add]
      abel
    rw [e, h2]
    abel

/-- The comparison from the cellular complex to the homotopy colimit. -/
def psiHom (h : ∀ (n : ℤ) (x : CellTerm B G n), cellD B G (n + 1) (cellD B G n x) = 0) :
    cellComplex B G h ⟶ totalDiagram (firstDiagram G) where
  f n := ModuleCat.ofHom (psiL B G n)
  comm' i j hij := by
    obtain rfl : i + 1 = j := hij
    have e : (cellComplex B G h).d i (i + 1) = ModuleCat.ofHom (cellD B G i) :=
      CochainComplex.of_d _ _ _ i
    rw [e, totalDiagram_d]
    apply ModuleCat.hom_ext
    exact LinearMap.ext fun x => psi_chain B G i x

lemma psiHom_quasiIso
    (h : ∀ (n : ℤ) (x : CellTerm B G n), cellD B G (n + 1) (cellD B G n x) = 0) :
    isQuasiIso (psiHom B G h) := by
  intro q
  obtain ⟨k, rfl⟩ : ∃ k : ℤ, q = k + 1 + 1 := ⟨q - 2, by ring⟩
  have ed : ∀ i : ℤ, (cellComplex B G h).d i (i + 1) = ModuleCat.ofHom (cellD B G i) :=
    fun i => CochainComplex.of_d _ _ _ i
  refine ImplicitAtlas.Full.DR.CompactDual.Gamma.bijective_homologyMap_of_pred
    (psiHom B G h) (k + 1) (k + 1 + 1) rfl ?_ ?_
  · rintro a ha ⟨b, hb⟩
    have hda : cellD B G (k + 1 + 1) a = 0 := by
      rw [ed] at ha
      exact ha
    have hdb : flagD (firstDiagram G) (k + 1) b = psiL B G (k + 1 + 1) a := by
      rw [totalDiagram_d] at hb
      exact hb
    obtain ⟨w', _, hw', _⟩ := cone_acyclic B G k _ Finset.univ rfl
      (fun _ _ _ _ => Finset.mem_univ _) a b (fun c h => absurd (Finset.mem_univ c) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) hda hdb
    refine ⟨w', ?_⟩
    rw [ed]
    exact hw'
  · intro z hz
    have hdz : flagD (firstDiagram G) (k + 1 + 1) z = psiL B G (k + 1 + 1 + 1) 0 := by
      rw [totalDiagram_d] at hz
      simp only [map_zero]
      exact hz
    obtain ⟨w', y, hw', hy⟩ := cone_acyclic B G (k + 1) _ Finset.univ rfl
      (fun _ _ _ _ => Finset.mem_univ _) 0 z (fun c _ => map_zero _)
      (fun _ _ h => absurd (Finset.mem_univ _) h) (map_zero _) hdz
    refine ⟨w', ?_, y, ?_⟩
    · rw [ed]
      exact hw'
    · rw [totalDiagram_d]
      exact hy.symm

end Total

/-- **Statement A.** -/
theorem proved : ∀ (R : Type) [CommRing R] (S : Type) [PartialOrder S] [Fintype S],
    CellPsiStatement R S := by
  intro R _ S _ _ B G
  refine ⟨cellD_sq B G, psiHom B G (cellD_sq B G), fun n a x => ?_,
    psiHom_quasiIso B G (cellD_sq B G)⟩
  show psiL B G n (DirectSum.lof R S (fun a => ↥((G.obj a).X (n + B.rank a))) a x) =
    psiValue B G n a x
  rw [psiL_lof, psiValue_eq]

end ImplicitAtlas.Impl.Full.FA.AugBoundaryAlgebra.Psi
end
