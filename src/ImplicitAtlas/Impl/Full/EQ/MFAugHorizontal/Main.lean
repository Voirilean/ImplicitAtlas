/-
Card EQ_MF_AUG_HORIZONTAL.
-/
import ImplicitAtlas.Impl.Full.EQ.MFAugHorizontal.Faces
import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Push
import ImplicitAtlas.Impl.Full.EQ.MFWellPosed.Face.Basic

/-!
# The double complex of augmented chains (Pardon §8.7.3, (8.7.23)–(8.7.24))

* `augmentedHorizDiff_sq`: the horizontal differential squares to zero;
* `augmented_anticomm`: the vertical and the horizontal differentials anticommute;
* `exists_augmentedHorizontal`: if the vertical differential squares to zero, the double complex
  exists for every linear order on the index set;
* `nonempty_relative`: both differentials descend to the relative chains.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFHoriz

open Classical
open ImplicitAtlas.Full.EQ.MFChainOps

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]

/-! ### Signs and the horizontal differential as one sum -/

/-- The sum of the simplex degrees before `b`. -/
def below [LinearOrder A] (k : A →₀ ℕ) (b : A) : ℕ :=
  (k.support.filter fun c => c < b).sum fun c => k c

theorem below_eq_sum [LinearOrder A] (k : A →₀ ℕ) (b : A) :
    below k b = k.sum fun c n => if c < b then n else 0 := by
  unfold below Finsupp.sum
  rw [Finset.sum_filter]

theorem below_augDec [LinearOrder A] (k : A →₀ ℕ) (a b : A) (ha : 0 < k a) :
    below (augDec k a) b + (if a < b then 1 else 0) = below k b := by
  have he : augDec k a + Finsupp.single a 1 = k := by
    ext c
    rw [Finsupp.add_apply, augDec_apply, Finsupp.single_apply]
    by_cases h : c = a
    · rw [if_pos h, if_pos h.symm, h]
      omega
    · rw [if_neg h, if_neg (Ne.symm h), add_zero]
  have h : below (augDec k a + Finsupp.single a 1) b =
      below (augDec k a) b + (if a < b then 1 else 0) := by
    rw [below_eq_sum, below_eq_sum, Finsupp.sum_add_index'
      (h := fun c n => if c < b then n else 0) (fun c => by dsimp only; split_ifs <;> rfl)
      (fun c m n => by dsimp only; split_ifs <;> simp),
      Finsupp.sum_single_index (by simp)]
  rw [he] at h
  exact h.symm

/-- The sign of the `j`-th face at `a` of a generator with member of dimension `d`. -/
def sgn [LinearOrder A] (d : ℕ) (k : A →₀ ℕ) (p : (_ : A) × ℕ) : ℤ :=
  (-1) ^ (d + below k p.1 + p.2)

/-- The positions of the faces of a product of simplices. -/
def faces (k : A →₀ ℕ) : Finset ((_ : A) × ℕ) :=
  k.support.sigma fun a => Finset.range (k a + 1)

theorem mem_faces (k : A →₀ ℕ) (p : (_ : A) × ℕ) : p ∈ faces k ↔ 0 < k p.1 ∧ p.2 ≤ k p.1 := by
  simp only [faces, Finset.mem_sigma, Finsupp.mem_support_iff, Finset.mem_range,
    Nat.pos_iff_ne_zero, Nat.lt_succ_iff]

theorem horizDiff_sum [LinearOrder A] (n : ℕ) (g : AugmentedGen Y A X)
    (x : AugmentedOr Y A X g) :
    augmentedHorizDiff Y A X n (augGen (n + 1) g x) =
      ∑ p ∈ faces g.k, sgn (Y.toFaceIndex.obj g.i).topDim g.k p •
        augGen n (hf g p.1 p.2) x := by
  rw [augmentedHorizDiff_augGen]
  unfold faces
  rw [Finset.sum_sigma]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' : 0 < g.k a := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha)
  rw [← Fin.sum_univ_eq_sum_range
    (fun j => sgn (Y.toFaceIndex.obj g.i).topDim g.k ⟨a, j⟩ • augGen n (hf g a j) x)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dif_pos ha']
  exact congrArg _ (augGen_hface n g a ha' j x)

/-! ### The horizontal differential squares to zero -/

/-- The partner of a pair of successive faces in the cancellation. -/
def swapFaces (q : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ) :=
  if q.1.1 = q.2.1 then
    if q.2.2 < q.1.2 then ⟨⟨q.1.1, q.2.2⟩, ⟨q.1.1, q.1.2 - 1⟩⟩
    else ⟨⟨q.1.1, q.2.2 + 1⟩, ⟨q.1.1, q.1.2⟩⟩
  else ⟨q.2, q.1⟩

theorem neg_one_pow_add_eq_zero {m n : ℕ} (h : (m + n) % 2 = 1) :
    (-1 : ℤ) ^ m + (-1 : ℤ) ^ n = 0 := by
  rcases Nat.even_or_odd m with hm | hm
  · have hn : Odd n := by
      rw [Nat.odd_iff]
      rw [Nat.even_iff] at hm
      omega
    rw [hm.neg_one_pow, hn.neg_one_pow]
    rfl
  · have hn : Even n := by
      rw [Nat.even_iff]
      rw [Nat.odd_iff] at hm
      omega
    rw [hm.neg_one_pow, hn.neg_one_pow]
    rfl

/-- The two terms of one cancelling pair, when both faces are in the same factor. -/
theorem pair_same [LinearOrder A] (n d : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g)
    (a : A) (j l : ℕ) (hj : j ≤ g.k a) (hl : l ≤ g.k a - 1) (ha : 1 < g.k a) (hlj : l < j) :
    (sgn d g.k ⟨a, j⟩ * sgn d (augDec g.k a) ⟨a, l⟩) • augGen n (hf (hf g a j) a l) x +
      (sgn d g.k ⟨a, l⟩ * sgn d (augDec g.k a) ⟨a, j - 1⟩) •
        augGen n (hf (hf g a l) a (j - 1)) x = 0 := by
  have he : augGen n (hf (hf g a j) a l) x = augGen n (hf (hf g a l) a (j - 1)) x := by
    refine augGen_hf_hf n g x a a a a j l l (j - 1) rfl fun c i => ?_
    have hi : i.val < augDec (augDec g.k a) a c + 1 := i.isLt
    simp only [augDec_apply] at hi
    simp only [vtx, Fin.coe_cast, augDec_apply]
    by_cases hc : c = a
    · subst hc
      simp only [if_true, true_and] at hi ⊢
      split_ifs <;> omega
    · simp only [if_neg hc] at hi ⊢
      simp only [hc, false_and, if_false]
  rw [he, ← add_smul]
  have hz : sgn d g.k ⟨a, j⟩ * sgn d (augDec g.k a) ⟨a, l⟩ +
      sgn d g.k ⟨a, l⟩ * sgn d (augDec g.k a) ⟨a, j - 1⟩ = 0 := by
    have hb : below (augDec g.k a) a = below g.k a := by
      have := below_augDec g.k a a (by omega)
      rwa [if_neg (lt_irrefl a), add_zero] at this
    unfold sgn
    simp only [hb]
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_add_eq_zero (by omega)
  rw [hz, zero_smul]

/-- The two terms of one cancelling pair, when the faces are in different factors. -/
theorem pair_diff [LinearOrder A] (n d : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g)
    (a b : A) (j l : ℕ) (hab : a < b) (hj : j ≤ g.k a) (hl : l ≤ g.k b) (ha : 0 < g.k a)
    (hb : 0 < g.k b) :
    (sgn d g.k ⟨a, j⟩ * sgn d (augDec g.k a) ⟨b, l⟩) • augGen n (hf (hf g a j) b l) x +
      (sgn d g.k ⟨b, l⟩ * sgn d (augDec g.k b) ⟨a, j⟩) • augGen n (hf (hf g b l) a j) x = 0 := by
  have hne : a ≠ b := ne_of_lt hab
  have he : augGen n (hf (hf g a j) b l) x = augGen n (hf (hf g b l) a j) x := by
    refine augGen_hf_hf n g x a b b a j l l j (augDec_comm _ _ _) fun c i => ?_
    have hi : i.val < augDec (augDec g.k a) b c + 1 := i.isLt
    simp only [augDec_apply] at hi
    simp only [vtx, Fin.coe_cast, augDec_apply]
    by_cases hca : c = a
    · subst hca
      simp only [if_neg hne, if_true, true_and] at hi ⊢
      simp only [hne, false_and, if_false]
      split_ifs <;> omega
    · by_cases hcb : c = b
      · subst hcb
        simp only [if_neg hca, if_true, true_and] at hi ⊢
        simp only [hca, false_and, if_false]
        split_ifs <;> omega
      · simp only [if_neg hca, if_neg hcb] at hi ⊢
        simp only [hca, hcb, false_and, if_false]
  rw [he, ← add_smul]
  have hz : sgn d g.k ⟨a, j⟩ * sgn d (augDec g.k a) ⟨b, l⟩ +
      sgn d g.k ⟨b, l⟩ * sgn d (augDec g.k b) ⟨a, j⟩ = 0 := by
    have h1 : below (augDec g.k a) b + 1 = below g.k b := by
      have := below_augDec g.k a b ha
      rwa [if_pos hab] at this
    have h2 : below (augDec g.k b) a = below g.k a := by
      have := below_augDec g.k b a hb
      rwa [if_neg (not_lt_of_gt hab), add_zero] at this
    unfold sgn
    simp only [h2]
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_add_eq_zero (by omega)
  rw [hz, zero_smul]

theorem augmentedHorizDiff_sq {I : Type} (Y : MFSet I) (A : Type) [LinearOrder A] (X : Type)
    [TopologicalSpace X] (n : ℕ) :
    (augmentedHorizDiff Y A X n).comp (augmentedHorizDiff Y A X (n + 1)) = 0 := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, LinearMap.zero_apply, horizDiff_sum, map_sum]
  have step : ∀ p ∈ faces g.k,
      augmentedHorizDiff Y A X n (sgn (Y.toFaceIndex.obj g.i).topDim g.k p •
          augGen (n + 1) (hf g p.1 p.2) x) =
        ∑ q ∈ faces (augDec g.k p.1),
          (sgn (Y.toFaceIndex.obj g.i).topDim g.k p *
              sgn (Y.toFaceIndex.obj g.i).topDim (augDec g.k p.1) q) •
            augGen n (hf (hf g p.1 p.2) q.1 q.2) x := by
    intro p _
    rw [map_smul]
    erw [horizDiff_sum n (hf g p.1 p.2) x]
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun q _ => smul_smul _ _ _
  rw [Finset.sum_congr rfl step, Finset.sum_sigma']
  set d := (Y.toFaceIndex.obj g.i).topDim
  -- membership in the index set of pairs
  have mem : ∀ q : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ),
      q ∈ (faces g.k).sigma (fun p => faces (augDec g.k p.1)) ↔
        (0 < g.k q.1.1 ∧ q.1.2 ≤ g.k q.1.1) ∧
          (0 < augDec g.k q.1.1 q.2.1 ∧ q.2.2 ≤ augDec g.k q.1.1 q.2.1) := by
    intro q
    rw [Finset.mem_sigma, mem_faces, mem_faces]
  refine Finset.sum_involution (fun q _ => swapFaces q) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, j⟩, ⟨b, l⟩⟩ hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem _).1 hq
    dsimp only at h1 h2 h3 h4 ⊢
    unfold swapFaces
    by_cases hab : a = b
    · subst hab
      rw [augDec_same] at h3 h4
      rw [if_pos rfl]
      by_cases hlj : l < j
      · rw [if_pos hlj]
        exact pair_same n d g x a j l h2 h4 (by omega) hlj
      · rw [if_neg hlj, add_comm]
        exact pair_same n d g x a (l + 1) j (by omega) (by omega) (by omega) (by omega)
    · rw [if_neg hab]
      rw [augDec_other g.k (Ne.symm hab)] at h3 h4
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact pair_diff n d g x a b j l hlt h2 h4 h1 h3
      · rw [add_comm]
        exact pair_diff n d g x b a l j hgt h4 h2 h3 h1
  · rintro ⟨⟨a, j⟩, ⟨b, l⟩⟩ _ _ h
    unfold swapFaces at h
    dsimp only at h
    split_ifs at h with hab hlj
    · have := congrArg (fun q => q.1.2) h
      dsimp only at this
      omega
    · have := congrArg (fun q => q.1.2) h
      dsimp only at this
      omega
    · exact hab (congrArg (fun q => q.2.1) h)
  · rintro ⟨⟨a, j⟩, ⟨b, l⟩⟩ hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem _).1 hq
    dsimp only at h1 h2 h3 h4
    refine (mem _).2 ?_
    unfold swapFaces
    dsimp only
    by_cases hab : a = b
    · subst hab
      rw [augDec_same] at h3 h4
      rw [if_pos rfl]
      split_ifs with hlj <;> dsimp only <;> rw [augDec_same] <;> omega
    · rw [if_neg hab]
      rw [augDec_other g.k (Ne.symm hab)] at h3 h4
      dsimp only
      rw [augDec_other g.k hab]
      exact ⟨⟨h3, h4⟩, h1, h2⟩
  · rintro ⟨⟨a, j⟩, ⟨b, l⟩⟩ hq
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := (mem _).1 hq
    dsimp only at h1 h2 h3 h4
    by_cases hab : a = b
    · subst hab
      by_cases hlj : l < j
      · have e1 : swapFaces (⟨⟨a, j⟩, ⟨a, l⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
            ⟨⟨a, l⟩, ⟨a, j - 1⟩⟩ := by
          unfold swapFaces
          rw [if_pos rfl, if_pos hlj]
        have e2 : swapFaces (⟨⟨a, l⟩, ⟨a, j - 1⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
            ⟨⟨a, j⟩, ⟨a, l⟩⟩ := by
          unfold swapFaces
          dsimp only
          rw [if_pos rfl, if_neg (by omega : ¬ j - 1 < l), Nat.sub_add_cancel (by omega : 1 ≤ j)]
        show swapFaces (swapFaces _) = _
        rw [e1, e2]
      · have e1 : swapFaces (⟨⟨a, j⟩, ⟨a, l⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
            ⟨⟨a, l + 1⟩, ⟨a, j⟩⟩ := by
          unfold swapFaces
          rw [if_pos rfl, if_neg hlj]
        have e2 : swapFaces (⟨⟨a, l + 1⟩, ⟨a, j⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
            ⟨⟨a, j⟩, ⟨a, l⟩⟩ := by
          unfold swapFaces
          dsimp only
          rw [if_pos rfl, if_pos (by omega : j < l + 1), Nat.add_sub_cancel]
        show swapFaces (swapFaces _) = _
        rw [e1, e2]
    · show swapFaces (swapFaces _) = _
      have e1 : swapFaces (⟨⟨a, j⟩, ⟨b, l⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
          ⟨⟨b, l⟩, ⟨a, j⟩⟩ := by
        unfold swapFaces
        rw [if_neg hab]
      have e2 : swapFaces (⟨⟨b, l⟩, ⟨a, j⟩⟩ : (_ : (_ : A) × ℕ) × ((_ : A) × ℕ)) =
          ⟨⟨a, j⟩, ⟨b, l⟩⟩ := by
        unfold swapFaces
        rw [if_neg (Ne.symm hab)]
      rw [e1, e2]

/-! ### The two differentials anticommute -/

theorem augmented_anticomm {I : Type} (Y : MFSet I) (A : Type) [LinearOrder A] (X : Type)
    [TopologicalSpace X] (n : ℕ) :
    (augmentedDiff Y A X n).comp (augmentedHorizDiff Y A X (n + 1)) +
      (augmentedHorizDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0 := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
  rw [LinearMap.add_apply, LinearMap.zero_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    horizDiff_sum, augmentedDiff_augGen, map_sum, map_sum]
  have h1 : ∀ p ∈ faces g.k,
      augmentedDiff Y A X n (sgn (Y.toFaceIndex.obj g.i).topDim g.k p •
          augGen (n + 1) (hf g p.1 p.2) x) =
        ∑ s : Y.toFaceIndex.face g.i,
          if Codim1 Y g.i s then
            sgn (Y.toFaceIndex.obj g.i).topDim g.k p •
              augGen n (vface (hf g p.1 p.2) s) (faceOr Y.toFaceIndex g.i s x)
          else 0 := by
    intro p _
    letI : Fintype (Y.toFaceIndex.face (hf g p.1 p.2).i) := Fintype.ofFinite _
    rw [map_smul]
    erw [augmentedDiff_augGen n (hf g p.1 p.2) x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr (by congr) fun s _ => ?_
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · exact smul_zero _
  rw [Finset.sum_congr rfl h1, Finset.sum_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hc : Codim1 Y g.i s
  swap
  · simp only [if_neg hc, Finset.sum_const_zero, map_zero, add_zero]
  simp only [if_pos hc]
  erw [horizDiff_sum n (vface g s) (faceOr Y.toFaceIndex g.i s x)]
  show ∑ p ∈ faces g.k, _ + ∑ p ∈ faces g.k, _ = 0
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hs : sgn (Y.toFaceIndex.obj g.i).topDim g.k p +
      sgn (Y.toFaceIndex.obj (vface g s).i).topDim (vface g s).k p = 0 := by
    have hd : (Y.toFaceIndex.obj (vface g s).i).topDim + 1 = (Y.toFaceIndex.obj g.i).topDim := hc
    have hk : (vface g s).k = g.k := rfl
    unfold sgn
    rw [hk]
    exact neg_one_pow_add_eq_zero (by omega)
  have he : augGen n (vface (hf g p.1 p.2) s) (faceOr Y.toFaceIndex g.i s x) =
      augGen n (hf (vface g s) p.1 p.2) (faceOr Y.toFaceIndex g.i s x) := rfl
  rw [he, ← add_smul, hs, zero_smul]

/-! ### The double complex -/

theorem exists_augmentedHorizontal {I : Type} (Y : MFSet I) (A X : Type)
    [TopologicalSpace X] [o : LinearOrder A]
    (hv : ∀ n, (augmentedDiff Y A X n).comp (augmentedDiff Y A X (n + 1)) = 0) :
    ∃ h : AugmentedHorizontal Y A X, h.indexOrder = o := by
  refine ⟨{ indexOrder := o
            d := fun n => augmentedHorizDiff Y A X n
            d_eq := fun _ => rfl
            vcomp := hv
            dcomp := fun n => augmentedHorizDiff_sq Y A X n
            totcomp := fun n => ?_ }, rfl⟩
  rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add, hv n,
    augmentedHorizDiff_sq Y A X n, zero_add, add_zero]
  exact augmented_anticomm Y A X n

theorem nonempty_relative {I I' : Type} (Y : MFSet I) (Y' : MFSet I') (A X : Type)
    [TopologicalSpace X] (X' : Set X) (φ : Y'.toFaceIndex.Hom Y.toFaceIndex) (hφ : φ.Valid)
    (h : AugmentedHorizontal Y A X) :
    Nonempty (AugmentedRelativeHorizontal Y Y' A X X' φ h) := by
  letI := h.indexOrder
  let val : C(X', X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hd : ∀ n, augmentedSupported Y Y' A X X' φ (n + 1) ≤
      (augmentedSupported Y Y' A X X' φ n).comap (augmentedDiff Y A X n) := by
    rintro n _ ⟨c, rfl⟩
    exact ⟨augmentedDiff Y' A X' n c, LinearMap.congr_fun
      (augmentedPush_diff (A := A) ImplicitAtlas.Full.EQ.MFWellPosed.Face.proved φ hφ val n) c⟩
  have he : ∀ n, augmentedSupported Y Y' A X X' φ (n + 1) ≤
      (augmentedSupported Y Y' A X X' φ n).comap (h.d n) := by
    rintro n _ ⟨c, rfl⟩
    rw [Submodule.mem_comap, h.d_eq n]
    exact ⟨augmentedHorizDiff Y' A X' n c, LinearMap.congr_fun
      (augmentedPush_horizDiff (A := A) φ hφ val n) c⟩
  refine ⟨{ d := fun n => Submodule.mapQ _ _ (augmentedDiff Y A X n) (hd n)
            induced := fun _ _ => rfl
            e := fun n => Submodule.mapQ _ _ (h.d n) (he n)
            inducedh := fun _ _ => rfl
            totcomp := fun n => ?_ }⟩
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  have ht := LinearMap.congr_fun (h.totcomp n) c
  exact congrArg (Submodule.mkQ (augmentedSupported Y Y' A X X' φ n)) ht

end ImplicitAtlas.Full.EQ.MFHoriz

end
