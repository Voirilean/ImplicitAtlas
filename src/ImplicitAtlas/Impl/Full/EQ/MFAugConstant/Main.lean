import ImplicitAtlas.Impl.Full.EQ.MFAugConstant.Core

/-!
# Contraction of the constant subcomplex to the zero column (Pardon §8.7)

Constructs the contracting homotopy `homotopy` on the constant subcomplex `constSubmodule`
(choosing the minimal nonzero index `a₀` under `h.indexOrder` and raising `k a₀` by `1` when
`k a₀` is odd, with sign `(-1)^q`), proves `d_tot ∘ H + H ∘ d_tot = id - augZero ∘ proj` on
`constSubmodule`, and deduces `proved` for `EQ_MF_AUG_CONSTANT`.
-/

noncomputable section

namespace ImplicitAtlas.Full.EQ.MFAugConstant

open Classical
open ImplicitAtlas.Full.EQ.MFChainOps
open ImplicitAtlas.Full.EQ.MFHoriz

variable {I : Type} {Y : MFSet I} {A X : Type} [TopologicalSpace X]

/-! ### Contracting homotopy on constant generators -/

/-- The contracting homotopy on `augmentedChain` (acting on the minimal nonzero index `a₀`
when `k a₀` is odd). -/
def homotopy (Y : MFSet I) (A X : Type) [TopologicalSpace X] [LinearOrder A] (n : ℕ) :
    augmentedChain Y A X n →ₗ[ℤ] augmentedChain Y A X (n + 1) :=
  DirectSum.toModule ℤ (AugmentedGenN Y A X n) (augmentedChain Y A X (n + 1)) fun g =>
    if hk : g.1.k.support.Nonempty then
      let a₀ := g.1.k.support.min' hk
      if g.1.k a₀ % 2 = 1 then
        ((-1 : ℤ) ^ (Y.toFaceIndex.obj g.1.i).topDim) •
          augGen (n + 1) (mkConstGen g.1.i (g.1.k + Finsupp.single a₀ 1) (baseMap g.1))
      else 0
    else 0

theorem homotopy_constGen [LinearOrder A] (n : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X)) (hd : AugmentedGen.degree Y A (mkConstGen i k f₀) = n)
    (x : MFOr Y.toFaceIndex i) :
    homotopy Y A X n (augGen n (mkConstGen i k f₀) x) =
      if hk : k.support.Nonempty then
        if k (k.support.min' hk) % 2 = 1 then
          ((-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim) •
            augGen (n + 1) (mkConstGen i (k + Finsupp.single (k.support.min' hk) 1) f₀) x
        else 0
      else 0 := by
  rw [augGen_of_degree hd]
  unfold homotopy
  rw [DirectSum.toModule_lof]
  by_cases hk : k.support.Nonempty
  · rw [dif_pos hk]
    have hk' : (mkConstGen i k f₀).k.support.Nonempty := hk
    rw [dif_pos hk']
    by_cases hodd : k (k.support.min' hk) % 2 = 1
    · rw [if_pos hodd]
      have hodd' : (mkConstGen i k f₀).k ((mkConstGen i k f₀).k.support.min' hk') % 2 = 1 := hodd
      rw [if_pos hodd', LinearMap.smul_apply, baseMap_mkConstGen]
      rfl
    · rw [if_neg hodd]
      have hodd' : ¬(mkConstGen i k f₀).k ((mkConstGen i k f₀).k.support.min' hk') % 2 = 1 := hodd
      rw [if_neg hodd']
      rfl
  · rw [dif_neg hk]
    have hk' : ¬(mkConstGen i k f₀).k.support.Nonempty := hk
    rw [dif_neg hk']
    rfl

theorem homotopy_constGen_zero [LinearOrder A] (n : ℕ) (i : I)
    (f₀ : C(Y.toFaceIndex.cell i, X)) (x : MFOr Y.toFaceIndex i) :
    homotopy Y A X n (augGen n (mkConstGen i 0 f₀) x) = 0 := by
  by_cases hd : AugmentedGen.degree Y A (mkConstGen i (0 : A →₀ ℕ) f₀) = n
  · rw [homotopy_constGen n i 0 f₀ hd x, dif_neg (by simp)]
  · rw [augGen_of_ne hd, map_zero]

/-! ### Finsupp support / `below` helpers -/

private theorem support_add_single_mem {k : A →₀ ℕ} {a₀ : A} (ha₀ : a₀ ∈ k.support) :
    (k + Finsupp.single a₀ 1).support = k.support := by
  ext b
  simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_apply]
  by_cases h : a₀ = b
  · subst h
    simp only [if_true]
    have hpos : k a₀ ≠ 0 := Finsupp.mem_support_iff.1 ha₀
    omega
  · simp [h]

private theorem below_min' [LinearOrder A] {k : A →₀ ℕ} (hk : k.support.Nonempty) :
    below k (k.support.min' hk) = 0 := by
  unfold below
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (Finset.min'_le k.support b hb.1) (not_le.2 hb.2)

private theorem below_add_single [LinearOrder A] (k : A →₀ ℕ) (a₀ b : A) :
    below (k + Finsupp.single a₀ 1) b = below k b + (if a₀ < b then 1 else 0) := by
  rw [below_eq_sum, below_eq_sum,
    Finsupp.sum_add_index' (fun c => by split_ifs <;> rfl)
      (fun c m n => by split_ifs <;> simp),
    Finsupp.sum_single_index (by simp)]

private theorem augDec_add_single_same (k : A →₀ ℕ) (a₀ : A) :
    augDec (k + Finsupp.single a₀ 1) a₀ = k := by
  ext b
  by_cases h : b = a₀
  · subst h
    simp [augDec_same]
  · simp [augDec_other _ h, Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem augDec_add_single_cancel (k : A →₀ ℕ) (a₀ : A) (ha₀ : 0 < k a₀) :
    augDec k a₀ + Finsupp.single a₀ 1 = k := by
  ext b
  by_cases h : b = a₀
  · subst h
    simp only [Finsupp.add_apply, augDec_same, Finsupp.single_eq_same]
    omega
  · simp [augDec_other _ h, Finsupp.single_eq_of_ne (Ne.symm h)]

private theorem augDec_add_single_comm (k : A →₀ ℕ) {a₀ b : A} (h : b ≠ a₀) :
    augDec (k + Finsupp.single a₀ 1) b = augDec k b + Finsupp.single a₀ 1 := by
  ext c
  by_cases hcb : c = b
  · subst hcb
    simp [augDec_same, Finsupp.single_eq_of_ne (Ne.symm h)]
  · by_cases hca : c = a₀
    · subst hca
      simp [augDec_other _ hcb]
    · simp [augDec_other _ hcb, Finsupp.single_eq_of_ne (Ne.symm hca)]

private theorem min'_augDec_of_ne [LinearOrder A] {k : A →₀ ℕ} (hk : k.support.Nonempty)
    {b : A} (hba : b ≠ k.support.min' hk) :
    ∃ hk' : (augDec k b).support.Nonempty,
      (augDec k b).support.min' hk' = k.support.min' hk := by
  set a₀ := k.support.min' hk
  have ha₀_mem : a₀ ∈ (augDec k b).support := by
    rw [Finsupp.mem_support_iff, augDec_other k (Ne.symm hba)]
    exact Finsupp.mem_support_iff.1 (Finset.min'_mem k.support hk)
  refine ⟨⟨a₀, ha₀_mem⟩, ?_⟩
  refine le_antisymm (Finset.min'_le _ _ ha₀_mem) ?_
  refine Finset.le_min' _ _ _ fun c hc => ?_
  have hc_k : c ∈ k.support := by
    rw [Finsupp.mem_support_iff] at hc ⊢
    by_cases hcb : c = b
    · subst hcb; rw [augDec_same] at hc; omega
    · rwa [augDec_other k hcb] at hc
  exact Finset.min'_le k.support c hc_k

private theorem min'_augDec_same_of_ge_two [LinearOrder A] {k : A →₀ ℕ} (hk : k.support.Nonempty)
    (hge : 2 ≤ k (k.support.min' hk)) :
    ∃ hk' : (augDec k (k.support.min' hk)).support.Nonempty,
      (augDec k (k.support.min' hk)).support.min' hk' = k.support.min' hk := by
  set a₀ := k.support.min' hk
  have hsupp : (augDec k a₀).support = k.support := by
    ext c
    simp only [Finsupp.mem_support_iff]
    by_cases hca : c = a₀
    · subst hca; rw [augDec_same]; omega
    · rw [augDec_other k hca]
  refine ⟨hsupp.symm ▸ hk, ?_⟩
  refine le_antisymm ?_ ?_
  · exact Finset.min'_le _ a₀ (hsupp.symm ▸ Finset.min'_mem k.support hk)
  · refine Finset.le_min' _ _ _ fun c hc => Finset.min'_le k.support c (hsupp ▸ hc)

/-! ### Vertical and horizontal homotopy identities -/

private theorem augmentedDiff_constGen (n : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X)) [inst : Fintype (Y.face i)] (x : MFOr Y.toFaceIndex i) :
    augmentedDiff Y A X n (augGen (n + 1) (mkConstGen i k f₀) x) =
      ∑ s : Y.face i, if Codim1 Y i s then
        augGen n (mkConstGen (Y.toFaceIndex.child i s) k (restrictBaseMap Y i s f₀))
          (faceOr Y.toFaceIndex i s x)
      else 0 := by
  letI : Fintype (Y.face (mkConstGen i k f₀).i) := inst
  exact augmentedDiff_augGen (Y := Y) (A := A) (X := X) n (mkConstGen i k f₀) x

theorem vert_homotopy_constGen [LinearOrder A] (m : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X))
    (hd : AugmentedGen.degree Y A (mkConstGen i k f₀) = m + 1)
    (x : MFOr Y.toFaceIndex i) :
    augmentedDiff Y A X (m + 1) (homotopy Y A X (m + 1) (augGen (m + 1) (mkConstGen i k f₀) x)) +
      homotopy Y A X m (augmentedDiff Y A X m (augGen (m + 1) (mkConstGen i k f₀) x)) = 0 := by
  haveI : Fintype (Y.face i) := Fintype.ofFinite _
  rw [homotopy_constGen (m + 1) i k f₀ hd x, augmentedDiff_constGen]
  split_ifs with hk hodd
  · set a₀ := k.support.min' hk
    rw [map_smul, augmentedDiff_constGen, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hc : Codim1 Y i s
    · rw [if_pos hc, if_pos hc]
      have hd_s : AugmentedGen.degree Y A
          (mkConstGen (Y.toFaceIndex.child i s) k (restrictBaseMap Y i s f₀)) = m := by
        have h1 : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
            (Y.toFaceIndex.obj i).topDim := hc
        have h2 : (Y.toFaceIndex.obj i).topDim + k.sum (fun _ r => r) = m + 1 := hd
        simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
        omega
      rw [homotopy_constGen m _ k _ hd_s _, dif_pos hk, if_pos hodd, ← add_smul]
      have hsign0 : (-1 : ℤ) ^ (Y.toFaceIndex.obj i).topDim +
          (-1 : ℤ) ^ (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim = 0 := by
        have h1 : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
            (Y.toFaceIndex.obj i).topDim := hc
        exact neg_one_pow_add_eq_zero (by omega)
      rw [hsign0, zero_smul]
    · rw [if_neg hc, if_neg hc, smul_zero, map_zero, add_zero]
  · rw [map_zero, zero_add, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hc
    · have hd_s : AugmentedGen.degree Y A
          (mkConstGen (Y.toFaceIndex.child i s) k (restrictBaseMap Y i s f₀)) = m := by
        have h1 : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
            (Y.toFaceIndex.obj i).topDim := hc
        have h2 : (Y.toFaceIndex.obj i).topDim + k.sum (fun _ r => r) = m + 1 := hd
        simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
        omega
      rw [homotopy_constGen m _ k _ hd_s _, dif_pos hk, if_neg hodd]
    · exact map_zero _
  · rw [map_zero, zero_add, map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    split_ifs with hc
    · have hd_s : AugmentedGen.degree Y A
          (mkConstGen (Y.toFaceIndex.child i s) k (restrictBaseMap Y i s f₀)) = m := by
        have h1 : (Y.toFaceIndex.obj (Y.toFaceIndex.child i s)).topDim + 1 =
            (Y.toFaceIndex.obj i).topDim := hc
        have h2 : (Y.toFaceIndex.obj i).topDim + k.sum (fun _ r => r) = m + 1 := hd
        simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
        omega
      rw [homotopy_constGen m _ k _ hd_s _, dif_neg hk]
    · exact map_zero _

theorem horiz_homotopy_constGen [LinearOrder A] (m : ℕ) (i : I) (k : A →₀ ℕ)
    (f₀ : C(Y.toFaceIndex.cell i, X))
    (hd : AugmentedGen.degree Y A (mkConstGen i k f₀) = m + 1)
    (hk : k.support.Nonempty) (x : MFOr Y.toFaceIndex i) :
    augmentedHorizDiff Y A X (m + 1)
        (homotopy Y A X (m + 1) (augGen (m + 1) (mkConstGen i k f₀) x)) +
      homotopy Y A X m
        (augmentedHorizDiff Y A X m (augGen (m + 1) (mkConstGen i k f₀) x)) =
      augGen (m + 1) (mkConstGen i k f₀) x := by
  set a₀ := k.support.min' hk
  set q := (Y.toFaceIndex.obj i).topDim
  have ha₀_mem : a₀ ∈ k.support := Finset.min'_mem k.support hk
  have ha₀_pos : 0 < k a₀ := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 ha₀_mem)
  rw [homotopy_constGen (m + 1) i k f₀ hd x, dif_pos hk, augmentedHorizDiff_constGen]
  by_cases hodd : k a₀ % 2 = 1
  · rw [if_pos hodd, map_smul, augmentedHorizDiff_constGen,
      support_add_single_mem ha₀_mem, Finset.smul_sum, map_sum, ← Finset.sum_add_distrib,
      ← Finset.add_sum_erase _ _ ha₀_mem]
    -- The `a₀` term gives `augGen (m + 1) (mkConstGen i k f₀) x`
    have hmain :
        (-1 : ℤ) ^ q •
          (if (k + Finsupp.single a₀ (1 : ℕ)) a₀ % 2 = 0 then
            (-1 : ℤ) ^ (q + below (k + Finsupp.single a₀ 1) a₀) •
              augGen (m + 1) (mkConstGen i (augDec (k + Finsupp.single a₀ 1) a₀) f₀) x
          else 0) +
        homotopy Y A X m
          (if k a₀ % 2 = 0 then
            (-1 : ℤ) ^ (q + below k a₀) • augGen m (mkConstGen i (augDec k a₀) f₀) x
          else 0) =
        augGen (m + 1) (mkConstGen i k f₀) x := by
      have hev : (k + Finsupp.single a₀ (1 : ℕ)) a₀ % 2 = 0 := by
        simp only [Finsupp.add_apply, Finsupp.single_eq_same]; omega
      have hne0 : k a₀ % 2 ≠ 0 := by omega
      rw [if_pos hev, if_neg hne0, map_zero, add_zero, augDec_add_single_same,
        below_add_single, if_neg (lt_irrefl a₀), add_zero, below_min' hk, add_zero,
        smul_smul, ← pow_add]
      have h2q : Even (q + q) := ⟨q, rfl⟩
      rw [h2q.neg_one_pow, one_smul]
    -- Every `b > a₀` cancels
    have hrest :
        ∑ b ∈ k.support.erase a₀,
          ((-1 : ℤ) ^ q •
            (if (k + Finsupp.single a₀ (1 : ℕ)) b % 2 = 0 then
              (-1 : ℤ) ^ (q + below (k + Finsupp.single a₀ 1) b) •
                augGen (m + 1) (mkConstGen i (augDec (k + Finsupp.single a₀ 1) b) f₀) x
            else 0) +
          homotopy Y A X m
            (if k b % 2 = 0 then
              (-1 : ℤ) ^ (q + below k b) • augGen m (mkConstGen i (augDec k b) f₀) x
            else 0)) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a₀ := (Finset.mem_erase.1 hb).1
      have hb_mem : b ∈ k.support := (Finset.mem_erase.1 hb).2
      have hb_pos : 0 < k b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hb_mem)
      have hab : a₀ < b := lt_of_le_of_ne (Finset.min'_le k.support b hb_mem) (Ne.symm hba)
      have hkb : (k + Finsupp.single a₀ (1 : ℕ)) b = k b := by
        simp [Finsupp.single_eq_of_ne (Ne.symm hba)]
      rw [hkb]
      by_cases hev : k b % 2 = 0
      · rw [if_pos hev, if_pos hev, map_smul, smul_smul, augDec_add_single_comm k hba]
        have hd_b : AugmentedGen.degree Y A (mkConstGen i (augDec k b) f₀) = m := by
          have hs := augDec_sum k b hb_pos
          have hd' : q + k.sum (fun _ r => r) = m + 1 := hd
          simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
          omega
        obtain ⟨hk', hmin'⟩ := min'_augDec_of_ne hk hba
        rw [homotopy_constGen m i (augDec k b) f₀ hd_b x, dif_pos hk', hmin',
          augDec_other k (Ne.symm hba), if_pos hodd, smul_smul, ← add_smul,
          below_add_single, if_pos hab, ← pow_add, ← pow_add]
        have hzero : (-1 : ℤ) ^ (q + (q + (below k b + 1))) +
            (-1 : ℤ) ^ (q + below k b + q) = 0 :=
          neg_one_pow_add_eq_zero (by omega)
        rw [hzero, zero_smul]
      · rw [if_neg hev, if_neg hev, smul_zero, map_zero, add_zero]
    rw [hmain, hrest, add_zero]
  · -- `k a₀` is even (hence `≥ 2`)
    have hev0 : k a₀ % 2 = 0 := by omega
    have hge2 : 2 ≤ k a₀ := by omega
    rw [if_neg hodd, map_zero, zero_add, map_sum, ← Finset.add_sum_erase _ _ ha₀_mem]
    -- The `a₀` term gives `augGen (m + 1) (mkConstGen i k f₀) x`
    have hmain :
        homotopy Y A X m
          (if k a₀ % 2 = 0 then
            (-1 : ℤ) ^ (q + below k a₀) • augGen m (mkConstGen i (augDec k a₀) f₀) x
          else 0) = augGen (m + 1) (mkConstGen i k f₀) x := by
      rw [if_pos hev0, map_smul]
      have hd_a : AugmentedGen.degree Y A (mkConstGen i (augDec k a₀) f₀) = m := by
        have hs := augDec_sum k a₀ ha₀_pos
        have hd' : q + k.sum (fun _ r => r) = m + 1 := hd
        simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
        omega
      obtain ⟨hk', hmin'⟩ := min'_augDec_same_of_ge_two hk hge2
      have hodd' : augDec k a₀ a₀ % 2 = 1 := by rw [augDec_same]; omega
      rw [homotopy_constGen m i (augDec k a₀) f₀ hd_a x, dif_pos hk', hmin', if_pos hodd',
        augDec_add_single_cancel k a₀ ha₀_pos, smul_smul, below_min' hk, add_zero, ← pow_add]
      have h2q : Even (q + q) := ⟨q, rfl⟩
      rw [h2q.neg_one_pow, one_smul]
    -- Every `b > a₀` vanishes under `homotopy`
    have hrest :
        ∑ b ∈ k.support.erase a₀,
          homotopy Y A X m
            (if k b % 2 = 0 then
              (-1 : ℤ) ^ (q + below k b) • augGen m (mkConstGen i (augDec k b) f₀) x
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun b hb => ?_
      have hba : b ≠ a₀ := (Finset.mem_erase.1 hb).1
      have hb_mem : b ∈ k.support := (Finset.mem_erase.1 hb).2
      have hb_pos : 0 < k b := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hb_mem)
      split_ifs with hev
      · rw [map_smul]
        have hd_b : AugmentedGen.degree Y A (mkConstGen i (augDec k b) f₀) = m := by
          have hs := augDec_sum k b hb_pos
          have hd' : q + k.sum (fun _ r => r) = m + 1 := hd
          simp only [AugmentedGen.degree, augmentedDegree, mkConstGen]
          omega
        obtain ⟨hk', hmin'⟩ := min'_augDec_of_ne hk hba
        rw [homotopy_constGen m i (augDec k b) f₀ hd_b x, dif_pos hk', hmin',
          augDec_other k (Ne.symm hba), if_neg hodd, smul_zero]
      · exact map_zero _
    rw [hmain, hrest, add_zero]

/-! ### Total homotopy identity on `constSubmodule` and main theorem -/

theorem total_homotopy_zero
    {c : augmentedChain Y A X 0} (hc : c ∈ constSubmodule Y A X 0) :
    c - augZero Y A X 0 (proj Y A X 0 c) = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨g, hg, x, rfl⟩
    have hdg : AugmentedGen.degree Y A g.1 = 0 := g.2
    have hk0 : g.1.k = 0 := by
      have hsum : g.1.k.sum (fun _ r => r) = 0 := by
        have h1 : (Y.toFaceIndex.obj g.1.i).topDim + g.1.k.sum (fun _ r => r) = 0 := hdg
        omega
      ext a
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      by_contra hne
      have ha : a ∈ g.1.k.support := Finsupp.mem_support_iff.2 hne
      have hle : g.1.k a ≤ g.1.k.sum (fun _ r => r) :=
        Finset.single_le_sum (f := fun b => g.1.k b) (fun _ _ => Nat.zero_le _) ha
      omega
    have hq0 : (Y.toFaceIndex.obj g.1.i).topDim = 0 := by
      have h1 : (Y.toFaceIndex.obj g.1.i).topDim + g.1.k.sum (fun _ r => r) = 0 := hdg
      omega
    rw [← augGen_of_degree hdg, augGen_eq_mkConstGen 0 hg x, hk0,
      proj_augGen_zero 0 g.1.i (baseMap g.1) hq0 x]
    have haug : augZero Y A X 0 (DirectSum.lof ℤ (MFGen Y.toFaceIndex X 0)
        (fun p => MFOr Y.toFaceIndex p.1.1) ⟨⟨g.1.i, baseMap g.1⟩, hq0⟩ x) =
        augGen 0 (mkConstGen g.1.i 0 (baseMap g.1)) x := by
      unfold augZero
      rw [DirectSum.toModule_lof, augGen_of_degree (by simpa [AugmentedGen.degree, augmentedDegree,
        mkConstGen] using hq0)]
      rfl
    rw [haug, sub_self]
  · simp
  · intro x y _ _ hx hy
    calc
      (x + y) - augZero Y A X 0 (proj Y A X 0 (x + y))
          = (x - augZero Y A X 0 (proj Y A X 0 x)) + (y - augZero Y A X 0 (proj Y A X 0 y)) := by
            rw [map_add, map_add]; abel
      _ = 0 := by rw [hx, hy, add_zero]
  · intro a x _ hx
    rw [map_smul, map_smul, ← smul_sub, hx, smul_zero]

theorem total_homotopy_succ (h : AugmentedHorizontal Y A X) (m : ℕ)
    {c : augmentedChain Y A X (m + 1)} (hc : c ∈ constSubmodule Y A X (m + 1)) :
    letI := h.indexOrder
    augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) c) +
      homotopy Y A X m (augmentedTotalDiff h m c) =
      c - augZero Y A X (m + 1) (proj Y A X (m + 1) c) := by
  letI := h.indexOrder
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hc
  · rintro _ ⟨g, hg, x, rfl⟩
    have hdg : AugmentedGen.degree Y A g.1 = m + 1 := g.2
    rw [← augGen_of_degree hdg]
    have heq : g.1 = mkConstGen g.1.i g.1.k (baseMap g.1) := eq_mkConstGen hg
    have hdg' : AugmentedGen.degree Y A (mkConstGen g.1.i g.1.k (baseMap g.1)) = m + 1 :=
      heq ▸ hdg
    rw [augGen_eq_mkConstGen (m + 1) hg x]
    set i := g.1.i
    set k := g.1.k
    set f₀ := baseMap g.1
    have hsplit :
        augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) (augGen (m + 1) (mkConstGen i k f₀) x)) +
          homotopy Y A X m (augmentedTotalDiff h m (augGen (m + 1) (mkConstGen i k f₀) x)) =
        (augmentedDiff Y A X (m + 1) (homotopy Y A X (m + 1) (augGen (m + 1) (mkConstGen i k f₀) x)) +
          homotopy Y A X m (augmentedDiff Y A X m (augGen (m + 1) (mkConstGen i k f₀) x))) +
        (augmentedHorizDiff Y A X (m + 1) (homotopy Y A X (m + 1) (augGen (m + 1) (mkConstGen i k f₀) x)) +
          homotopy Y A X m (augmentedHorizDiff Y A X m (augGen (m + 1) (mkConstGen i k f₀) x))) := by
      unfold augmentedTotalDiff
      rw [LinearMap.add_apply, LinearMap.add_apply, h.d_eq (m + 1), h.d_eq m, map_add]
      abel
    rw [hsplit, vert_homotopy_constGen m i k f₀ hdg' x, zero_add]
    by_cases hk : k.support.Nonempty
    · have hk0 : k ≠ 0 := by intro h0; simp [h0] at hk
      rw [horiz_homotopy_constGen m i k f₀ hdg' hk x,
        proj_augGen_ne_zero (m + 1) (mkConstGen i k f₀) hk0 x, map_zero, sub_zero]
    · have hk0 : k = 0 := by
        rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hk
        exact hk
      rw [hk0] at hdg' ⊢
      have hq : (Y.toFaceIndex.obj i).topDim = m + 1 := by
        simpa [AugmentedGen.degree, augmentedDegree, mkConstGen] using hdg'
      rw [homotopy_constGen_zero, map_zero, zero_add, augmentedHorizDiff_constGen,
        Finsupp.support_zero, Finset.sum_empty, map_zero, proj_augGen_zero (m + 1) i f₀ hq x]
      have haug : augZero Y A X (m + 1) (DirectSum.lof ℤ (MFGen Y.toFaceIndex X (m + 1))
          (fun p => MFOr Y.toFaceIndex p.1.1) ⟨⟨i, f₀⟩, hq⟩ x) =
          augGen (m + 1) (mkConstGen i 0 f₀) x := by
        unfold augZero
        rw [DirectSum.toModule_lof, augGen_of_degree hdg']
        rfl
      rw [haug, sub_self]
  · simp
  · intro x y _ _ hx hy
    simp only [map_add] at hx hy ⊢
    calc
      augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) x) +
          augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) y) +
          (homotopy Y A X m (augmentedTotalDiff h m x) +
            homotopy Y A X m (augmentedTotalDiff h m y))
          = (augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) x) +
              homotopy Y A X m (augmentedTotalDiff h m x)) +
            (augmentedTotalDiff h (m + 1) (homotopy Y A X (m + 1) y) +
              homotopy Y A X m (augmentedTotalDiff h m y)) := by abel
      _ = (x - augZero Y A X (m + 1) (proj Y A X (m + 1) x)) +
          (y - augZero Y A X (m + 1) (proj Y A X (m + 1) y)) := by rw [hx, hy]
      _ = x + y - (augZero Y A X (m + 1) (proj Y A X (m + 1) x) +
          augZero Y A X (m + 1) (proj Y A X (m + 1) y)) := by abel
  · intro a x _ hx
    simp only [map_smul, ← smul_add, ← smul_sub, hx]

/-- Main theorem for `EQ_MF_AUG_CONSTANT`: the constant subcomplex contracts onto the zero column
in homology, and `augZero` reflects boundaries from the constant subcomplex. -/
theorem proved :
    ∀ {I : Type} (Y : MFSet I) (A X : Type) [TopologicalSpace X] (h : AugmentedHorizontal Y A X),
      let S := fun n => Submodule.span ℤ
        {x : augmentedChain Y A X n | ∃ g : AugmentedGenN Y A X n,
          (∀ (m : Y.toFaceIndex.cell g.1.i) (v w : (a : A) → mfSimplex (g.1.k a)),
            g.1.f (m, v) = g.1.f (m, w)) ∧
          x ∈ LinearMap.range (DirectSum.lof ℤ (AugmentedGenN Y A X n)
            (fun p => AugmentedOr Y A X p.1) g)}
      (∀ n (z : augmentedTotalCycles h n), z.val ∈ S n →
        ∃ w : mfCycles Y.toFaceIndex X n,
          z.val - augZero Y A X n w.val ∈ augmentedTotalBoundaries h n) ∧
      (∀ n (w : mfCycles Y.toFaceIndex X n) (x : augmentedChain Y A X (n+1)),
        x ∈ S (n+1) → augmentedTotalDiff h n x = augZero Y A X n w.val →
        w.val ∈ mfBoundaries Y.toFaceIndex X n) := by
  intro I Y A X _ h
  letI := h.indexOrder
  refine ⟨?_, ?_⟩
  · intro n z hz
    have hz' : z.val ∈ constSubmodule Y A X n := hz
    cases n with
    | zero =>
      refine ⟨⟨proj Y A X 0 z.val, trivial⟩, ?_⟩
      rw [total_homotopy_zero hz']
      exact Submodule.zero_mem _
    | succ m =>
      have hw : proj Y A X (m + 1) z.val ∈ mfCycles Y.toFaceIndex X (m + 1) := by
        show mfDiff Y.toFaceIndex X m (proj Y A X (m + 1) z.val) = 0
        rw [← proj_totalDiff_mem h m hz', z.2, map_zero]
      refine ⟨⟨proj Y A X (m + 1) z.val, hw⟩, ?_⟩
      have hhom := total_homotopy_succ h m hz'
      have hdz : augmentedTotalDiff h m z.val = 0 := z.2
      rw [hdz, map_zero, add_zero] at hhom
      exact ⟨homotopy Y A X (m + 1) z.val, hhom⟩
  · intro n w x hx hdx
    have hx' : x ∈ constSubmodule Y A X (n + 1) := hx
    refine ⟨proj Y A X (n + 1) x, ?_⟩
    rw [← proj_totalDiff_mem h n hx', hdx, proj_augZero]

end ImplicitAtlas.Full.EQ.MFAugConstant

end
