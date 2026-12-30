import ImplicitAtlas.Specs.Full.EQ.MFPLTriCoreFlags

/-!
Geometry of strict flags of weak sign profiles (card `EQ_MF_PL_FLAG_GEOMETRY`).

A strict flag `p₀, …, pₙ` has strictly increasing weak sign profiles, so its
vertices are pairwise distinct (finiteness), every barycentric point keeps the
weak signs of `p₀`, and the sign tests separating consecutive vertices form a
triangular system, which gives affine independence.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFPLFlagGeometry

open ImplicitAtlas.Full.EQ ImplicitAtlas.Full.EQ.MFPLTriCore
open Set
open scoped Classical

variable {b : ℕ}

/-- An affine function evaluated on a linear combination with arbitrary total weight. -/
lemma affine_combination {ι : Type*} [Fintype ι] (t : Euc b →ᵃ[ℝ] ℝ) (w : ι → ℝ)
    (f : ι → Euc b) :
    t (∑ i, w i • f i) = (∑ i, w i * t (f i)) + (1 - ∑ i, w i) * t 0 := by
  have h : ∀ x, t x = t.linear x + t 0 := fun x => by
    simpa using t.map_vadd 0 x
  have h' : ∀ i, w i * t (f i) = t.linear (w i • f i) + w i * t 0 := fun i => by
    rw [h (f i), map_smul, smul_eq_mul]
    ring
  rw [h (∑ i, w i • f i), map_sum, Finset.sum_congr rfl (fun i _ => h' i),
    Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

lemma mem_profile_true {H : Tests b} (t : ↥H) (x : Euc b) :
    (t, true) ∈ profile H x ↔ 0 ≤ t.val x := Iff.rfl

lemma mem_profile_false {H : Tests b} (t : ↥H) (x : Euc b) :
    (t, false) ∈ profile H x ↔ t.val x ≤ 0 := Iff.rfl

/-- Every barycentric point of a monotone flag keeps the weak signs of the first vertex. -/
lemma weak_signs (H : Tests b) {n : ℕ} (f : Fin (n + 1) → Euc b)
    (hf : Monotone fun i => profile H (f i)) (v : Fin (n + 1) → ℝ)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∑ i, v i = 1) :
    profile H (f 0) ⊆ profile H (∑ i, v i • f i) := by
  rintro ⟨t, s⟩ hq
  have hall : ∀ i, (t, s) ∈ profile H (f i) := fun i => hf (Fin.zero_le i) hq
  have he := affine_combination t.val v f
  rw [hv1, sub_self, zero_mul, add_zero] at he
  cases s
  · rw [mem_profile_false, he]
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (hv0 i) ((mem_profile_false _ _).1 (hall i))
  · rw [mem_profile_true, he]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hv0 i) ((mem_profile_true _ _).1 (hall i))

/-- With positive weights the sign profile is exactly that of the first vertex. -/
lemma profile_of_pos (H : Tests b) {n : ℕ} (f : Fin (n + 1) → Euc b)
    (hf : Monotone fun i => profile H (f i)) (v : Fin (n + 1) → ℝ)
    (hv : ∀ i, 0 < v i) (hv1 : ∑ i, v i = 1) :
    profile H (∑ i, v i • f i) = profile H (f 0) := by
  refine Set.Subset.antisymm ?_ (weak_signs H f hf v (fun i => (hv i).le) hv1)
  rintro ⟨t, s⟩ hq
  have he := affine_combination t.val v f
  rw [hv1, sub_self, zero_mul, add_zero] at he
  cases s
  · rw [mem_profile_false] at hq ⊢
    by_contra hc
    have h0 : 0 < t.val (f 0) := lt_of_not_ge hc
    have hmem : (t, true) ∈ profile H (f 0) := (mem_profile_true _ _).2 h0.le
    have hall : ∀ i, 0 ≤ t.val (f i) := fun i =>
      (mem_profile_true _ _).1 (hf (Fin.zero_le i) hmem)
    have hpos : 0 < ∑ i, v i * t.val (f i) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hv i).le (hall i))
        ⟨0, Finset.mem_univ _, mul_pos (hv 0) h0⟩
    rw [he] at hq
    exact absurd hq (not_le.2 hpos)
  · rw [mem_profile_true] at hq ⊢
    by_contra hc
    have h0 : t.val (f 0) < 0 := lt_of_not_ge hc
    have hmem : (t, false) ∈ profile H (f 0) := (mem_profile_false _ _).2 h0.le
    have hall : ∀ i, t.val (f i) ≤ 0 := fun i =>
      (mem_profile_false _ _).1 (hf (Fin.zero_le i) hmem)
    have hneg : 0 < ∑ i, v i * (-t.val (f i)) :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hv i).le (neg_nonneg.2 (hall i)))
        ⟨0, Finset.mem_univ _, mul_pos (hv 0) (neg_pos.2 h0)⟩
    simp only [mul_neg, Finset.sum_neg_distrib, Left.neg_pos_iff] at hneg
    rw [he] at hq
    exact absurd hq (not_le.2 hneg)

/-- Consecutive vertices are separated by a test which vanishes on all later vertices. -/
lemma separating (H : Tests b) {n : ℕ} (f : Fin (n + 1) → Euc b)
    (hf : StrictMono fun i => profile H (f i)) (i : Fin (n + 1)) (hi : (i : ℕ) < n) :
    ∃ t : ↥H, t.val (f i) ≠ 0 ∧ ∀ j, i < j → t.val (f j) = 0 := by
  let k : Fin (n + 1) := ⟨i + 1, by omega⟩
  have hik : i < k := by
    show (i : ℕ) < i + 1
    omega
  have hss : profile H (f i) ⊂ profile H (f k) := hf hik
  obtain ⟨⟨t, s⟩, hk, hni⟩ := Set.exists_of_ssubset hss
  have hsub : profile H (f i) ⊆ profile H (f k) := hss.subset
  have hne : t.val (f i) ≠ 0 := by
    intro h0
    apply hni
    cases s
    · exact (mem_profile_false _ _).2 h0.le
    · exact (mem_profile_true _ _).2 h0.ge
  have hzero : t.val (f k) = 0 := by
    cases s
    · have h1 : ¬ t.val (f i) ≤ 0 := fun h => hni ((mem_profile_false _ _).2 h)
      have h2 : (t, true) ∈ profile H (f i) :=
        (mem_profile_true _ _).2 (le_of_lt (lt_of_not_ge h1))
      exact le_antisymm ((mem_profile_false _ _).1 hk)
        ((mem_profile_true _ _).1 (hsub h2))
    · have h1 : ¬ 0 ≤ t.val (f i) := fun h => hni ((mem_profile_true _ _).2 h)
      have h2 : (t, false) ∈ profile H (f i) :=
        (mem_profile_false _ _).2 (le_of_lt (lt_of_not_ge h1))
      exact le_antisymm ((mem_profile_false _ _).1 (hsub h2))
        ((mem_profile_true _ _).1 hk)
  refine ⟨t, hne, fun j hj => ?_⟩
  have hkj : k ≤ j := by
    show (i : ℕ) + 1 ≤ j
    exact hj
  have hm : profile H (f k) ⊆ profile H (f j) := hf.monotone hkj
  exact le_antisymm
    ((mem_profile_false _ _).1 (hm ((mem_profile_false _ _).2 hzero.le)))
    ((mem_profile_true _ _).1 (hm ((mem_profile_true _ _).2 hzero.ge)))

/-- The vertices of a strict flag are affinely independent. -/
lemma independent (H : Tests b) {n : ℕ} (f : Fin (n + 1) → Euc b)
    (hf : StrictMono fun i => profile H (f i)) (w : Fin (n + 1) → ℝ)
    (hsum : ∑ i, w i • f i = 0) (h1 : ∑ i, w i = 0) : w = 0 := by
  have key : ∀ m : ℕ, ∀ i : Fin (n + 1), (i : ℕ) = m → w i = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hlow : ∀ j, j < i → w j = 0 := fun j hj => ih j (by rw [← hi]; exact hj) j rfl
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 i.isLt) with hin | hin
      · obtain ⟨t, ht, hz⟩ := separating H f hf i hin
        have he := affine_combination t.val w f
        rw [hsum, h1, sub_zero, one_mul] at he
        have hs : ∑ j, w j * t.val (f j) = w i * t.val (f i) := by
          refine Finset.sum_eq_single i (fun j _ hj => ?_)
            (fun h => absurd (Finset.mem_univ i) h)
          rcases lt_or_gt_of_ne hj with h | h
          · rw [hlow j h, zero_mul]
          · rw [hz j h, mul_zero]
        rw [hs] at he
        have h0 : w i * t.val (f i) = 0 := by linarith
        exact (mul_eq_zero.1 h0).resolve_right ht
      · have hs : ∑ j, w j = w i := by
          refine Finset.sum_eq_single i (fun j _ hj => hlow j (lt_of_le_of_ne ?_ hj))
            (fun h => absurd (Finset.mem_univ i) h)
          show (j : ℕ) ≤ i
          have := j.isLt
          omega
        rw [← hs]
        exact h1
  exact funext fun i => key i i rfl

theorem proved : FlagGeometry := by
  intro b H C hC
  refine ⟨?_, ?_⟩
  · have hfin : (⋃ n ∈ Set.Iio hC.toFinset.card,
        (fun f : Fin (n + 1) → Euc b => (⟨n, f⟩ : Flag b)) ''
          Set.pi Set.univ (fun _ => C)).Finite :=
      (Set.finite_Iio _).biUnion fun n _ => (Set.Finite.pi fun _ => hC).image _
    refine hfin.subset fun p hp => ?_
    obtain ⟨n, f⟩ := p
    have hinj : Function.Injective f := fun i j h =>
      hp.2.injective (by simp only [h])
    have hcard : n + 1 ≤ hC.toFinset.card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := hC.toFinset)
        (fun i _ => hC.mem_toFinset.2 (hp.1 i)) hinj.injOn
      simpa using this
    simp only [Set.mem_iUnion, Set.mem_Iio, Set.mem_image]
    exact ⟨n, by omega, f, fun i _ => hp.1 i, rfl⟩
  · intro p hp
    obtain ⟨n, f⟩ := p
    refine ⟨fun v => ?_, fun v hv => ?_, ?_⟩
    · exact weak_signs H f hp.2.monotone v.val v.property.1 v.property.2
    · exact profile_of_pos H f hp.2.monotone v.val hv v.property.2
    · let A : (Fin (n + 1) → ℝ) →ₗ[ℝ] Euc b := ∑ i, (LinearMap.proj i).smulRight (f i)
      let S : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ i, LinearMap.proj i
      have hA : ∀ w, A w = ∑ i, w i • f i := fun w => by simp [A, LinearMap.sum_apply]
      have hS : ∀ w, S w = ∑ i, w i := fun w => by simp [S, LinearMap.sum_apply]
      have hker : LinearMap.ker (A.prod S) = ⊥ := by
        rw [LinearMap.ker_eq_bot']
        intro w hw
        exact independent H f hp.2 w ((hA w).symm.trans (congrArg Prod.fst hw))
          ((hS w).symm.trans (congrArg Prod.snd hw))
      obtain ⟨G, hG⟩ := LinearMap.exists_leftInverse_of_injective (A.prod S) hker
      refine ⟨A.toAffineMap, (G.comp (LinearMap.inl ℝ (Euc b) ℝ)).toAffineMap +
        AffineMap.const ℝ (Euc b) (G (0, 1)), fun v => ⟨?_, ?_⟩⟩
      · exact (hA v.val).symm
      · have hv : (A.prod S) v.val = (point (⟨n, f⟩ : Flag b) v, (1 : ℝ)) :=
          Prod.ext (hA v.val) ((hS v.val).trans v.property.2)
        show G (point (⟨n, f⟩ : Flag b) v, (0 : ℝ)) + G (0, 1) = v.val
        rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, ← hv]
        exact LinearMap.congr_fun hG v.val

end ImplicitAtlas.Full.EQ.MFPLFlagGeometry
