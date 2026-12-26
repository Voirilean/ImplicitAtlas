import ImplicitAtlas.Impl.Full.EQ.MFChainOps.Cross

/-!
# Relabelling the index set of the augmented chains

An injection `e : A ↪ C` of index sets sends a generator with multi-degree `k` to the generator
with multi-degree `embDomain e k` whose simplex factor at `e a` is the factor at `a`.  The sign is
the Koszul sign of the induced reordering of the simplex factors,

`(-1)^(Σ_{a < b, e b < e a} k_a k_b)`.

`relabel` commutes with the vertical and the horizontal differential, with pushforward, and
preserves the chains supported in subspaces.  No statement has a premise.
-/

open Set

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFChainOps

open Classical

/-! ### The Koszul sign of a reordering -/

section Sign

variable {A C : Type} [LinearOrder A] [LinearOrder C] (e : A ↪ C)

/-- The bilinear form counting the inverted pairs. -/
def invForm (f g : A →₀ ℕ) : ℕ :=
  f.sum fun a n => g.sum fun b m => if a < b ∧ e b < e a then n * m else 0

/-- `Σ_{a < b, e b < e a} k_a k_b`. -/
def koszul (k : A →₀ ℕ) : ℕ := invForm e k k

/-- The sign of the relabelling. -/
def koszulSign (k : A →₀ ℕ) : ℤ := (-1) ^ koszul e k

theorem invForm_add_left (f f' g : A →₀ ℕ) :
    invForm e (f + f') g = invForm e f g + invForm e f' g := by
  unfold invForm
  refine Finsupp.sum_add_index' (fun a => ?_) (fun a n n' => ?_)
  · exact Finset.sum_eq_zero fun b _ => by simp only [zero_mul, ite_self]
  · rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    split_ifs
    · rw [add_mul]
    · rfl

theorem invForm_add_right (f g g' : A →₀ ℕ) :
    invForm e f (g + g') = invForm e f g + invForm e f g' := by
  unfold invForm
  rw [← Finsupp.sum_add]
  refine Finsupp.sum_congr fun a _ => ?_
  refine Finsupp.sum_add_index' (fun b => ?_) (fun b m m' => ?_)
  · simp only [mul_zero, ite_self]
  · split_ifs
    · rw [mul_add]
    · rfl

theorem invForm_single_left (a : A) (g : A →₀ ℕ) :
    invForm e (Finsupp.single a 1) g = g.sum fun b m => if a < b ∧ e b < e a then m else 0 := by
  unfold invForm
  rw [Finsupp.sum_single_index]
  · simp only [one_mul]
  · exact Finset.sum_eq_zero fun b _ => by simp only [zero_mul, ite_self]

theorem invForm_single_right (a : A) (f : A →₀ ℕ) :
    invForm e f (Finsupp.single a 1) = f.sum fun b n => if b < a ∧ e a < e b then n else 0 := by
  unfold invForm
  refine Finsupp.sum_congr fun b _ => ?_
  rw [Finsupp.sum_single_index]
  · simp only [mul_one]
  · simp only [mul_zero, ite_self]

theorem augDec_add_single (k : A →₀ ℕ) (a : A) (ha : 0 < k a) :
    augDec k a + Finsupp.single a 1 = k := by
  ext b
  by_cases h : b = a
  · subst h
    rw [Finsupp.add_apply, augDec_same, Finsupp.single_eq_same]
    omega
  · rw [Finsupp.add_apply, augDec_other _ h, Finsupp.single_eq_of_ne (Ne.symm h), add_zero]

/-- The change of the sign exponent under a face of the factor at `a`. -/
theorem koszul_augDec (k : A →₀ ℕ) (a : A) (ha : 0 < k a) :
    koszul e k = koszul e (augDec k a) +
      ((augDec k a).sum (fun b m => if a < b ∧ e b < e a then m else 0) +
        (augDec k a).sum (fun b m => if b < a ∧ e a < e b then m else 0)) := by
  have h : koszul e (augDec k a + Finsupp.single a 1) = koszul e (augDec k a) +
      ((augDec k a).sum (fun b m => if a < b ∧ e b < e a then m else 0) +
        (augDec k a).sum (fun b m => if b < a ∧ e a < e b then m else 0)) := by
    unfold koszul
    rw [invForm_add_left, invForm_add_right, invForm_add_right, invForm_single_left,
      invForm_single_left, invForm_single_right]
    have h0 : (Finsupp.single a 1 : A →₀ ℕ).sum
        (fun b m => if a < b ∧ e b < e a then m else 0) = 0 := by
      rw [Finsupp.sum_single_index]
      · exact if_neg fun h => lt_irrefl a h.1
      · exact ite_self 0
    rw [h0]
    omega
  rwa [augDec_add_single k a ha] at h

theorem below_embDomain (k : A →₀ ℕ) (a : A) :
    below (Finsupp.embDomain e k) (e a) = k.sum fun b m => if e b < e a then m else 0 := by
  rw [below_eq, Finsupp.sum_embDomain]
  refine Finsupp.sum_congr fun b _ => ?_
  simp only [ite_mul, one_mul, zero_mul]

/-- The sum over `augDec k a` of a weight vanishing at `a` is the sum over `k`. -/
theorem sum_augDec_of_zero (k : A →₀ ℕ) (a : A) (ha : 0 < k a) (P : A → Prop) [DecidablePred P]
    (hP : ¬ P a) :
    (augDec k a).sum (fun b m => if P b then m else 0) =
      k.sum (fun b m => if P b then m else 0) := by
  conv_rhs => rw [← augDec_add_single k a ha]
  have hadd : (augDec k a + Finsupp.single a 1).sum (fun b m => if P b then m else 0) =
      (augDec k a).sum (fun b m => if P b then m else 0) +
        (Finsupp.single a 1 : A →₀ ℕ).sum (fun b m => if P b then m else 0) :=
    Finsupp.sum_add_index' (h := fun b m => if P b then m else 0) (fun _ => ite_self 0)
      (fun b m m' => by
        show (if P b then m + m' else 0) = (if P b then m else 0) + if P b then m' else 0
        split_ifs <;> rfl)
  have hone : (Finsupp.single a 1 : A →₀ ℕ).sum (fun b m => if P b then m else 0) = 0 := by
    rw [Finsupp.sum_single_index]
    · exact if_neg hP
    · exact ite_self 0
  rw [hadd, hone, add_zero]

/-- The parity statement behind the compatibility with the horizontal differential. -/
theorem koszul_below (k : A →₀ ℕ) (a : A) (ha : 0 < k a) :
    koszul e k + below (Finsupp.embDomain e k) (e a) =
      below k a + koszul e (augDec k a) +
        2 * (augDec k a).sum (fun b m => if a < b ∧ e b < e a then m else 0) := by
  have h1 : below (Finsupp.embDomain e k) (e a) =
      (augDec k a).sum (fun b m => if e b < e a then m else 0) := by
    rw [below_embDomain]
    exact (sum_augDec_of_zero k a ha (fun b => e b < e a) (lt_irrefl _)).symm
  have h2 : below k a = (augDec k a).sum (fun b m => if b < a then m else 0) := by
    rw [below_eq]
    simp only [ite_mul, one_mul, zero_mul]
    exact (sum_augDec_of_zero k a ha (fun b => b < a) (lt_irrefl _)).symm
  have h3 : (augDec k a).sum (fun b m => if b < a ∧ e a < e b then m else 0) +
        (augDec k a).sum (fun b m => if e b < e a then m else 0) =
      (augDec k a).sum (fun b m => if b < a then m else 0) +
        (augDec k a).sum (fun b m => if a < b ∧ e b < e a then m else 0) := by
    rw [← Finsupp.sum_add, ← Finsupp.sum_add]
    refine Finsupp.sum_congr fun b _ => ?_
    by_cases hb : b = a
    · subst hb
      simp only [lt_irrefl, false_and, if_false]
    have he : e b ≠ e a := e.injective.ne hb
    rcases lt_or_gt_of_ne hb with h4 | h4 <;> rcases lt_or_gt_of_ne he with h5 | h5
    · simp only [h4, h5, h4.not_lt, h5.not_lt, and_true, and_false, true_and, false_and, if_true,
        if_false, add_zero, zero_add]
    · simp only [h4, h5, h4.not_lt, h5.not_lt, and_true, and_false, true_and, false_and, if_true,
        if_false, add_zero, zero_add]
    · simp only [h4, h5, h4.not_lt, h5.not_lt, and_true, and_false, true_and, false_and, if_true,
        if_false, add_zero, zero_add]
    · simp only [h4, h5, h4.not_lt, h5.not_lt, and_true, and_false, true_and, false_and, if_true,
        if_false, add_zero, zero_add]
  rw [koszul_augDec e k a ha, h1, h2]
  omega

end Sign

/-! ### The relabelled generator -/

section Generators

variable {I I' : Type} {Y : MFSet I} {Y' : MFSet I'} {A C X X' : Type} [TopologicalSpace X]
  [TopologicalSpace X'] (e : A ↪ C)

theorem total_embDomain (k : A →₀ ℕ) :
    (Finsupp.embDomain e k).sum (fun _ n => n) = k.sum (fun _ n => n) :=
  Finsupp.sum_embDomain

theorem augDec_embDomain (k : A →₀ ℕ) (a : A) :
    augDec (Finsupp.embDomain e k) (e a) = Finsupp.embDomain e (augDec k a) := by
  ext c
  by_cases hc : ∃ b, e b = c
  · obtain ⟨b, rfl⟩ := hc
    rw [Finsupp.embDomain_apply]
    by_cases h : b = a
    · subst h
      rw [augDec_same, augDec_same, Finsupp.embDomain_apply]
    · rw [augDec_other _ (e.injective.ne h), augDec_other _ h, Finsupp.embDomain_apply]
  · have h1 : c ∉ Set.range e := hc
    rw [augDec_other _ (fun h => hc ⟨a, h.symm⟩), Finsupp.embDomain_notin_range _ _ _ h1,
      Finsupp.embDomain_notin_range _ _ _ h1]

/-- The relabelled generator. -/
def relG (g : AugmentedGen Y A X) : AugmentedGen Y C X where
  i := g.i
  k := Finsupp.embDomain e g.k
  f := fun z => g.f (z.1, fun a => mfSimplexCast (Finsupp.embDomain_apply e g.k a) (z.2 (e a)))
  cont := g.cont.comp (continuous_fst.prod_mk (continuous_pi fun a =>
    (mfSimplexCast _).continuous.comp ((continuous_apply (e a)).comp continuous_snd)))

theorem degree_relG (g : AugmentedGen Y A X) :
    AugmentedGen.degree Y C (relG e g) = AugmentedGen.degree Y A g := by
  unfold AugmentedGen.degree augmentedDegree relG
  dsimp only
  rw [total_embDomain]

theorem augGen_hface_relG (n : ℕ) (g : AugmentedGen Y A X) (a : A) (ha : 0 < g.k a)
    (ha' : 0 < (relG e g).k (e a)) (j : Fin ((relG e g).k (e a) + 1)) (j' : Fin (g.k a + 1))
    (hj : j'.val = j.val) (x : AugmentedOr Y A X g) :
    augGen n (hface (relG e g) (e a) ha' j) x = augGen n (relG e (hface g a ha j')) x := by
  refine augGen_congr (augDec_embDomain e g.k a) (fun u w w' hw => ?_) _
  have e1 : (fun b => mfSimplexCast (Finsupp.embDomain_apply e g.k b)
        (augFace (Finsupp.embDomain e g.k) (e a) ha' j w (e b))) =
      augFace g.k a ha j'
        (fun b => mfSimplexCast (Finsupp.embDomain_apply e (augDec g.k a) b) (w' (e b))) := by
    funext b
    apply sval_injective
    rw [sval_cast]
    by_cases h : b = a
    · subst h
      have h1 : augDec (Finsupp.embDomain e g.k) (e b) (e b) = g.k b - 1 := by
        rw [augDec_same, Finsupp.embDomain_apply]
      have h2 : augDec g.k b b = g.k b - 1 := augDec_same g.k b
      have y1 : sval (mfSimplexCast h1 (w (e b))) = sval (w (e b)) := sval_cast _ _
      have y2 : sval (mfSimplexCast h1 (w (e b))) =
          sval (mfSimplexCast (Finsupp.embDomain_apply e (augDec g.k b) b) (w' (e b))) :=
        y1.trans ((hw _).trans (sval_cast _ _).symm)
      have hlt : j.val < g.k b - 1 + 2 := by
        have := j'.isLt
        omega
      rw [sval_augFace_same (k := Finsupp.embDomain e g.k) (a := e b) ha' j w h1 _ y1
          ⟨j.val, hlt⟩ rfl,
        sval_augFace_same (k := g.k) (a := b) ha j'
          (fun c => mfSimplexCast (Finsupp.embDomain_apply e (augDec g.k b) c) (w' (e c))) h2 _ y2
          ⟨j.val, hlt⟩ hj.symm]
    · rw [sval_augFace_ne (k := Finsupp.embDomain e g.k) (a := e a) ha' j w (e.injective.ne h),
        sval_augFace_ne (k := g.k) (a := a) ha j'
          (fun c => mfSimplexCast (Finsupp.embDomain_apply e (augDec g.k a) c) (w' (e c))) h,
        sval_cast]
      exact hw _
  show g.f (u, fun b => mfSimplexCast (Finsupp.embDomain_apply e g.k b)
      (augFace (Finsupp.embDomain e g.k) (e a) ha' j w (e b))) =
    g.f (u, augFace g.k a ha j'
      (fun b => mfSimplexCast (Finsupp.embDomain_apply e (augDec g.k a) b) (w' (e b))))
  rw [e1]

variable [LinearOrder A] [LinearOrder C]

/-- **Relabelling of the index set.** -/
def relabel (n : ℕ) : augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y C X n :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X n) _ fun g =>
    koszulSign e g.1.k • augGen n (relG e g.1)

theorem relabel_augGen (n : ℕ) (g : AugmentedGen Y A X) (x : AugmentedOr Y A X g) :
    relabel e n (augGen n g x) = koszulSign e g.k • augGen n (relG e g) x := by
  by_cases h : AugmentedGen.degree Y A g = n
  · rw [augGen_of_degree h]
    unfold relabel
    rw [DirectSum.toModule_lof]
    rfl
  · have h' : AugmentedGen.degree Y C (relG e g) ≠ n := by
      rw [degree_relG]
      exact h
    rw [augGen_of_ne h, augGen_of_ne h', map_zero, smul_zero]

theorem relabel_diff (n : ℕ) :
    (relabel e n).comp (augmentedDiff Y A X n) =
      (augmentedDiff Y C X n).comp (relabel e (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  letI := Fintype.ofFinite (Y.toFaceIndex.face g.i)
  letI : Fintype (Y.toFaceIndex.face (relG e g).i) := this
  rw [LinearMap.comp_apply, LinearMap.comp_apply, relabel_augGen, map_smul, augmentedDiff_augGen,
    augmentedDiff_augGen, map_sum]
  refine Eq.trans ?_ (Finset.smul_sum (r := koszulSign e g.k) (s := Finset.univ)
    (f := fun s : Y.toFaceIndex.face g.i =>
      if Codim1 Y g.i s then augGen n (vface (relG e g) s) (faceOr Y.toFaceIndex g.i s x)
      else 0)).symm
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs with hs
  · rw [relabel_augGen]
    rfl
  · rw [map_zero, smul_zero]

theorem relabel_horizDiff (n : ℕ) :
    (relabel e n).comp (augmentedHorizDiff Y A X n) =
      (augmentedHorizDiff Y C X n).comp (relabel e (n + 1)) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, relabel_augGen, map_smul,
    augmentedHorizDiff_augGen, augmentedHorizDiff_augGen, map_sum]
  have hsupp : (relG e g).k.support = g.k.support.map e := Finsupp.support_embDomain e g.k
  rw [hsupp, Finset.sum_map, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hk : (relG e g).k (e a) = g.k a := Finsupp.embDomain_apply e g.k a
  rw [map_sum, Finset.smul_sum]
  symm
  refine Fintype.sum_equiv (finCongr (by rw [hk])) _ _ fun j => ?_
  by_cases ha : 0 < g.k a
  swap
  · have ha' : ¬ 0 < (relG e g).k (e a) := by
      rw [hk]
      exact ha
    rw [dif_neg ha', dif_neg ha, smul_zero, map_zero]
  have ha' : 0 < (relG e g).k (e a) := by
    rw [hk]
    exact ha
  set j' : Fin (g.k a + 1) := finCongr (by rw [hk]) j with hj'
  have hj : j'.val = j.val := rfl
  rw [dif_pos ha', dif_pos ha, map_smul, relabel_augGen,
    augGen_hface_relG e n g a ha ha' j j' hj, smul_smul, smul_smul]
  congr 1
  show (-1 : ℤ) ^ koszul e g.k * (-1) ^ ((Y.toFaceIndex.obj g.i).topDim +
      below (Finsupp.embDomain e g.k) (e a) + j.val) =
    (-1) ^ ((Y.toFaceIndex.obj g.i).topDim + below g.k a + j'.val) *
      (-1) ^ koszul e (augDec g.k a)
  rw [hj, ← pow_add, ← pow_add]
  refine pow_even_shift (z := (augDec g.k a).sum fun b m => if a < b ∧ e b < e a then m else 0) ?_
  have h := koszul_below e g.k a ha
  omega

/-! ### Naturality and subspaces -/

theorem relabel_push (φ : Y.toFaceIndex.Hom Y'.toFaceIndex) (hφ : φ.Valid) (τ : C(X, X'))
    (n : ℕ) :
    (relabel e n).comp (augmentedPush Y Y' A X X' φ τ n) =
      (augmentedPush Y Y' C X X' φ τ n).comp (relabel e n) := by
  refine augChain_hom_ext _ _ fun g x _ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, augmentedPush_augGen φ hφ, relabel_augGen,
    relabel_augGen, map_smul, augmentedPush_augGen φ hφ]
  rfl

theorem relabel_mem_subspace {T : Set X} (n : ℕ) (c : augmentedChain Y A X n)
    (hc : c ∈ augmentedSubspaceChains Y A T n) :
    relabel e n c ∈ augmentedSubspaceChains Y C T n := by
  refine subspaceChains_le_comap (relabel e n) (augmentedSubspaceChains Y C T n)
    (fun g x _ hT => ?_) hc
  rw [relabel_augGen]
  refine Submodule.smul_mem _ _ (augGen_mem_subspace _ _ ?_)
  rintro _ ⟨z, rfl⟩
  exact hT ⟨_, rfl⟩

end Generators

end ImplicitAtlas.Full.EQ.MFChainOps

end
